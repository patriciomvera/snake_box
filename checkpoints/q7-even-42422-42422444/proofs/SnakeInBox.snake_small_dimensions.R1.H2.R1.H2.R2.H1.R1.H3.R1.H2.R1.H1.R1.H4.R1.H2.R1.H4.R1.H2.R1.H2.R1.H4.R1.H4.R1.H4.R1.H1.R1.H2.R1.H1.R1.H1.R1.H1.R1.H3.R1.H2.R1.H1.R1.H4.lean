import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s21350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715425583125804515368) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 1071971068778758224) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178579089) (lf 7453367404769078444074) (lf 132505178579089) (lf 132505178579089)) (lf 3178785)) (node (node (lf 112710479126669) (lf 131952938975276) (lf 112710479126669) (lf 112710479126669)) (node (lf 91880723694654925561987088) (lf 7453367386077380771848) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1794139) (lf 3473761)) (node (node (lf 10256632915856606773254) (lf 123157516910646) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575905) (lf 6124994653782087483412) (lf 4362575905) (lf 4362575905)) (lf 13134604253569890156580) (lf 954857684640038923)) (node (node (lf 53330676293661) (lf 128657088397396) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 7674737332057157451802) (lf 129207314768067) (lf 129207314768067)) (lf 132507124957392) (lf 123154362826848))) (node (node (node (lf 1335443) (lf 8633995053186144632872) (lf 1335443) (lf 1335443)) (node (lf 10994466657705893576714) (lf 7231799291609604079624) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698569923) (lf 127557308121136) (lf 14698569923) (lf 14698569923)) (lf 3244337)) (node (node (lf 1433745) (lf 8855355988668131672116) (lf 1433745) (lf 1433745)) (node (lf 33538661720085) (lf 1044949471886704648) (lf 33538661720085) (lf 33538661720085)) (lf 14832853197) (lf 3506539)) (node (node (lf 87970997764232) (lf 8855392024062220468288) (lf 87970997764232) (lf 87970997764232)) (node (lf 15235342531) (lf 8191327227616722354196) (lf 15235342531) (lf 15235342531)) (lf 9076870067985174806694) (lf 963870384875814966)) (node (node (lf 1335331) (lf 128657222615126) (lf 1335331) (lf 1335331)) (node (lf 121510062301387) (lf 7969876233336327274528) (lf 121510062301387) (lf 121510062301387)) (lf 958565) (lf 15704342539))) (node (node (node (lf 13221666949) (lf 7084360466799689891884) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350181) (lf 7305649318299359805448) (lf 33538393350181) (lf 33538393350181)) (node (lf 990910679573102740) (lf 7969930296323065118788) (lf 990910679573102740) (lf 990910679573102740)) (lf 3408201)) (node (node (lf 3288473609) (lf 8855446060660679245876) (lf 3288473609) (lf 3288473609)) (node (lf 4362510377) (lf 7969687071156861091852) (lf 4362510377) (lf 4362510377)) (lf 122610245099679) (lf 3219847)) (node (node (lf 10478020867438799962124) (lf 131954281152576) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 127553415544854) (lf 1630279) (lf 1630279)) (lf 1062978719843958954) (lf 12885426187)) (node (node (lf 55528357437477) (lf 8855491120846208843872) (lf 55528357437477) (lf 55528357437477)) (node (lf 1695823) (lf 7969885242734605287460) (lf 1695823) (lf 1695823)) (lf 2015448) (lf 7822230220953321111580))) (node (node (node (lf 106507) (lf 864785693166534700) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 7305676339897124077576) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061472918) (lf 8781623065464292442182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490133)) (node (node (lf 14161191059) (lf 8633995060882726027318) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 7969759128750899150860) (lf 4094074909) (lf 4094074909)) (lf 1013431976714764496) (lf 10470088732)) (node (node (lf 6375596059) (lf 963886875201421396) (lf 6375596059) (lf 6375596059)) (node (lf 5973254153) (lf 8781541974282720559126) (lf 5973254153) (lf 5973254153)) (lf 1080995317913796782) (lf 1080980467862077524)) (node (node (lf 56628540203047) (lf 765696607303057434) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 7305793449980110340134) (lf 14966972615) (lf 14966972615)) (lf 3260681) (lf 954848889621086236)))) (node (node (node (node (lf 548883) (lf 7084369471799921393704) (lf 548883) (lf 548883)) (node (lf 3288670245) (lf 7231754255613330292744) (lf 3288670245) (lf 3288670245)) (node (lf 1080987069898670224) (lf 7674755355251759988778) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3162407)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 1044942874816839688) (lf 3691421747) (lf 3691421747)) (lf 12765696388194831515674) (lf 3391845)) (node (node (lf 14429905047) (lf 12214632502) (lf 14429905047) (lf 14429905047)) (node (lf 1581246) (lf 7969714097152671875092) (lf 1581246) (lf 1581246)) (lf 13208400242012121219142) (lf 1053936877918584843)) (node (node (lf 10805829789) (lf 119861129461846) (lf 10805829789) (lf 10805829789)) (node (lf 8634058123378647646346) (lf 7453223284083444187168) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1007667) (lf 15033491552))) (node (node (node (lf 872488965) (lf 954855486690852904) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 8191029983444245594120) (lf 15772000427) (lf 15772000427)) (node (lf 46734814781461) (lf 7674728344649111994430) (lf 46734814781461) (lf 46734814781461)) (lf 3506485)) (node (node (lf 1695883) (lf 954862083760619572) (lf 1695883) (lf 1695883)) (node (lf 12148162708) (lf 8781623031379431981064) (lf 12148162708) (lf 12148162708)) (lf 15101304989) (lf 3408241)) (node (node (lf 118757994430600) (lf 8634040102376557953088) (lf 118757994430600) (lf 118757994430600)) (node (lf 1613893) (lf 7305631311597431685142) (lf 1613893) (lf 1613893)) (lf 16175145129) (lf 1080963975187660854)) (node (node (lf 11208532131) (lf 1053962166686482522) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 7453232293481722200100) (lf 112713566560397) (lf 112713566560397)) (lf 7986798679) (lf 7822176177757792567324))) (node (node (node (lf 319495) (lf 8264952087519248678956) (lf 319495) (lf 319495)) (node (lf 11068316684945203691532) (lf 6272640657369000624136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 52232775720983) (lf 1044953873959813188) (lf 52232775720983) (lf 52232775720983)) (lf 3244363)) (node (node (lf 5436219409) (lf 12080414772) (lf 5436219409) (lf 5436219409)) (node (lf 171528109342760) (lf 7969714092754625363980) (lf 171528109342760) (lf 171528109342760)) (lf 1008928926440472734) (lf 3441021)) (node (node (lf 88521223397517) (lf 116561923440716) (lf 88521223397517) (lf 88521223397517)) (node (lf 963883583311200390) (lf 8191210135125922136086) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906726061) (lf 1008918473160097803)) (node (node (lf 99517145063587) (lf 15435874404) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449747535) (lf 891803990382477350) (lf 7449747535) (lf 7449747535)) (lf 1007707) (lf 8855247889082935050268))) (node (node (node (lf 1155211) (lf 112161729380396) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 882780298319101960) (lf 4228243495) (lf 4228243495)) (node (lf 5973401685) (lf 1044953874765119568) (lf 5973401685) (lf 5973401685)) (lf 3424599)) (node (node (lf 1220629) (lf 8265096208204882935862) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 936825693676109836) (lf 12953575607) (lf 12953575607)) (lf 1013430876934635680) (lf 954855489039663144)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (node (lf 1477229061658411016) (lf 8191291199919214952470) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 1974385) (lf 1008923970718318603)) (node (node (lf 100616656707747) (lf 909820591472197674) (lf 100616656707747) (lf 100616656707747)) (node (lf 1712209) (lf 1044942876830105638) (lf 1712209) (lf 1712209)) (lf 3162383) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (node (lf 128104447402149) (lf 7969624018563054534664) (lf 128104447402149) (lf 128104447402149)) (node (lf 6107603027) (lf 1071961172301299760) (lf 6107603027) (lf 6107603027)) (lf 3162411)) (node (node (lf 7527046286980976582794) (lf 8265006135112823734324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12148170899) (lf 7969885227341442498568) (lf 12148170899) (lf 12148170899)) (lf 122610245001371) (lf 3539301)) (node (node (lf 14563860629) (lf 131953610063926) (lf 14563860629) (lf 14563860629)) (node (lf 1597507) (lf 7969741118750436147220) (lf 1597507) (lf 1597507)) (lf 135805324288199) (lf 954862082686615563)) (node (node (lf 12953329821) (lf 123159664394326) (lf 12953329821) (lf 12953329821)) (node (lf 44535388921869) (lf 7453250305681208459296) (lf 44535388921869) (lf 44535388921869)) (lf 111830139851395718072385586) (lf 131950455947364))) (node (node (node (lf 9463472261) (lf 119858042454056) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 7674539163777948139528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544308436063486509076) (lf 8191246185913173721150) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227961)) (node (node (lf 1433759) (lf 116560312827956) (lf 1433759) (lf 1433759)) (node (lf 4228309015) (lf 7453151215494289850380) (lf 4228309015) (lf 4228309015)) (lf 8265136760400524181660) (lf 3506545)) (node (node (lf 14698111123) (lf 8486511185782886891584) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 7305658333195195957270) (lf 55531042086981) (lf 55531042086981)) (lf 13355992209000575549482) (lf 963875882433953856)) (node (node (lf 11476983971) (lf 126458467762266) (lf 11476983971) (lf 11476983971)) (node (lf 121510062301325) (lf 909817289648767012) (lf 121510062301325) (lf 121510062301325)) (lf 2023639) (lf 7084324429206577840156))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (node (lf 130303739125901) (lf 7305658325498614562824) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511405016791359471638) (lf 8191264204709729747014) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3490125)) (node (node (lf 10805715081) (lf 131953475846196) (lf 10805715081) (lf 10805715081)) (node (lf 12752142506) (lf 7674584201973245181964) (lf 12752142506) (lf 12752142506)) (lf 1585320401457315920) (lf 3383707)) (node (node (lf 121506840682645) (lf 8634058123372137234508) (lf 121506840682645) (lf 121506840682645)) (node (lf 5436399685) (lf 7969876227838769135638) (lf 5436399685) (lf 5436399685)) (lf 1080994218401956012) (lf 963886877550231636)) (node (node (lf 99517413499013) (lf 131956831289446) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 127554489286694) (lf 7449862223) (lf 7449862223)) (lf 1941725) (lf 819740900799725596))) (node (node (node (lf 1155085) (lf 119858310889516) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 972852292208689160) (lf 12819226795) (lf 12819226795)) (lf 14564384981) (lf 3391835)) (node (node (lf 14295408787) (lf 8265105215404137693238) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 7969876222341210996748) (lf 106115691372703) (lf 106115691372703)) (lf 7181492323) (lf 92365687947275)) (node (node (lf 10671579287) (lf 1035944469373681748) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 7969714100451206758426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1657386792661942320) (lf 1053959967663112203)) (node (node (lf 6715398561535624495238) (lf 891820486613844036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 62128917192781) (lf 1044943976341749798) (lf 62128917192781) (lf 62128917192781)) (lf 3162391) (lf 10469802012)))) (node (node (node (node (lf 1597575) (lf 864783494143279144) (lf 1597575) (lf 1597575)) (node (lf 1044928033423917192) (lf 5903633718300100444168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916739) (lf 936857579513495600) (lf 14295916739) (lf 14295916739)) (lf 3457325)) (node (node (lf 81605370723245044590002182) (lf 105565196386356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1482805) (lf 7674755336560062316552) (lf 1482805) (lf 1482805)) (lf 999920078253801626) (lf 3359083)) (node (node (lf 10805747849) (lf 112163071557696) (lf 10805747849) (lf 10805747849)) (node (lf 14161584323) (lf 7305793440084505690132) (lf 14161584323) (lf 14161584323)) (lf 9076870068535266394278) (lf 12080701492)) (node (node (lf 12953329809) (lf 14362116182) (lf 12953329809) (lf 12953329809)) (node (lf 1495239061920104460) (lf 7969849211738563002400) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1859795) (lf 1080990363466727526))) (node (node (node (lf 10000375941) (lf 11275108392) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 7305631303900850290696) (lf 26941055131661) (lf 26941055131661)) (node (lf 990910679573217476) (lf 7674737355146901635140) (lf 990910679573217476) (lf 990910679573217476)) (lf 3522881)) (node (node (lf 1140957193) (lf 117659824472116) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 6125012663782550487052) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025195735) (lf 3506547)) (node (node (lf 18143888236557) (lf 12885721152) (lf 18143888236557) (lf 18143888236557)) (node (lf 954875284410613892) (lf 855766396733620246) (lf 954875284410613892) (lf 954875284410613892)) (lf 131407411765419) (lf 1035933476472012864)) (node (node (lf 15235113123) (lf 1053965465221365856) (lf 15235113123) (lf 15235113123)) (node (lf 8117504253868195217548) (lf 7305793448880598712356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577650871) (lf 8633850931400998748188))) (node (node (node (lf 11342520453) (lf 7527136367765052981292) (lf 11342520453) (lf 11342520453)) (node (lf 129753983303820) (lf 8191102041038283653128) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061571270) (lf 1044949476047454278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375445)) (node (node (lf 1812127763) (lf 105565330604086) (lf 1812127763) (lf 1812127763)) (node (lf 4362575925) (lf 7231889365801174908940) (lf 4362575925) (lf 4362575925)) (lf 123710025179345) (lf 1008892084880637963)) (node (node (lf 2214846491) (lf 13691027532) (lf 2214846491) (lf 2214846491)) (node (lf 5436399625) (lf 7674737329858134196246) (lf 5436399625) (lf 5436399625)) (lf 132507192090831) (lf 116557293060180)) (node (node (lf 810742502000967812) (lf 891787501265010696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040730831) (lf 7674701309857208188966) (lf 16040730831) (lf 16040730831)) (lf 3482023) (lf 8633941003393546321948))) (node (node (node (lf 86321394720901) (lf 11543543852) (lf 86321394720901) (lf 86321394720901)) (node (lf 35737416605737) (lf 7305766411889671651336) (lf 35737416605737) (lf 35737416605737)) (lf 15101272277) (lf 3318163)) (node (node (lf 12147925125) (lf 117659958689846) (lf 12147925125) (lf 12147925125)) (node (lf 4362592305) (lf 7674755338759085572108) (lf 4362592305) (lf 4362592305)) (lf 15772442819) (lf 11274616843)) (node (node (lf 14966579351) (lf 8634112170965712289876) (lf 14966579351) (lf 14966579351)) (node (lf 120410282221763) (lf 7305676349792728727578) (lf 120410282221763) (lf 120410282221763)) (lf 132507192074449) (lf 119853479051275)) (node (node (lf 8486322024707295297670) (lf 972886379015635014) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 101553901350691461298487312) (lf 8191327237512327004198) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3440925) (lf 131951865233436))))) (node (node (node (node (node (lf 155653) (lf 7084360464600666636328) (lf 155653) (lf 155653)) (node (lf 3288670247) (lf 5534653800828964536328) (lf 3288670247) (lf 3288670247)) (node (lf 1080987069898670284) (lf 7969876238833885413418) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211553)) (node (node (lf 112711552868493) (lf 7084369478396991160372) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645491191848) (lf 7674728314962298044424) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 12765696389844703002698) (lf 3490145)) (node (node (lf 10256777031044682629126) (lf 1035927976699265078) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362477601) (lf 7305586274501646270484) (lf 4362477601) (lf 4362477601)) (lf 1603345245796859940) (lf 981879282806915083)) (node (node (lf 10625612834976808796176) (lf 131955623329876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 7969885237237047148570) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 132506990739664) (lf 123152013983755))) (node (node (node (lf 1597587) (lf 112161460944936) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 7305586267904576503816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 999917870841004080) (lf 14698569875) (lf 14698569875)) (lf 3260721)) (node (node (lf 1695889) (lf 112162266251316) (lf 1695889) (lf 1695889)) (node (lf 93091568025196665124454420) (lf 8781587002582412951560) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14832853149) (lf 3539307)) (node (node (lf 118757994446996) (lf 116561118134336) (lf 118757994446996) (lf 118757994446996)) (node (lf 14161633475) (lf 720658406972850198) (lf 14161633475) (lf 14161633475)) (lf 16175145191) (lf 1008906381149601846)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323595) (lf 7674737335355692335136) (lf 130306155323595) (lf 130306155323595)) (lf 958549) (lf 16107233392))) (node (node (node (lf 13221798021) (lf 7527082324569524437036) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 7453223270889304653832) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 8191291225207982391364) (lf 1761367) (lf 1761367)) (lf 3457353)) (node (node (lf 5435957257) (lf 123157382692916) (lf 5435957257) (lf 5435957257)) (node (lf 1405158271735988264) (lf 8781343810401557757964) (lf 1405158271735988264) (lf 1405158271735988264)) (lf 1008928926708973774) (lf 3375485)) (node (node (lf 10478020865789331144716) (lf 8486457149184428113996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5839052867) (lf 7231979443291280621590) (lf 5839052867) (lf 5839052867)) (lf 1071985919098699946) (lf 954875280248963148)) (node (node (lf 55528894308389) (lf 128657893703776) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436465227) (lf 7969930278730879074340) (lf 5436465227) (lf 5436465227)) (lf 16510681304) (lf 7896017197248293535772))) (node (node (node (lf 221195) (lf 8633941012189639344172) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 7453250292487068925960) (lf 4228259887) (lf 4228259887)) (node (lf 9076798001593970114710) (lf 1044957172628963398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3539285)) (node (node (lf 10403111059) (lf 8855355989767643299894) (lf 10403111059) (lf 10403111059)) (node (lf 4094009373) (lf 8191120057635816423436) (lf 4094009373) (lf 4094009373)) (lf 1013431976714764448) (lf 10469212171)) (node (node (lf 4228112407) (lf 8634040113371674230868) (lf 4228112407) (lf 4228112407)) (node (lf 5973352457) (lf 7674755344256643710998) (lf 5973352457) (lf 5973352457)) (lf 1080995317913600174) (lf 14228185172)) (node (node (lf 88858040197222780681601030) (lf 909811795379175450) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714439) (lf 7674728331454972461094) (lf 16040714439) (lf 16040714439)) (lf 3293449) (lf 8486457122796149047324)))) (node (node (node (node (lf 1106053) (lf 7896026211044618059816) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 7305541231908302716936) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080987069898653840) (lf 8191264189316566958122) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3227943)) (node (node (lf 6346382602072256233604) (lf 7527136372163099492404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 8781532959386884407304) (lf 12282405043) (lf 12282405043)) (lf 122610379350171) (lf 3424613)) (node (node (lf 7896026205551422750854) (lf 8855473083357955145782) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953567392) (lf 7453223277486374420500) (lf 12953567392) (lf 12953567392)) (lf 13208400238163494748198) (lf 1080958476085461003)) (node (node (lf 12953329823) (lf 8486511197877514797142) (lf 12953329823) (lf 12953329823)) (node (lf 8634058124478159274122) (lf 7231871362397781671968) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 811091) (lf 15033171979))) (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (node (lf 11745452195) (lf 1044917586049024008) (lf 11745452195) (lf 11745452195)) (node (lf 12544308436063486623812) (lf 7969876249829001691198) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3522869)) (node (node (lf 1302663) (lf 8486457135990288580660) (lf 1302663) (lf 1302663)) (node (lf 12148048020) (lf 1044957168468213768) (lf 12148048020) (lf 12148048020)) (lf 14832804045) (lf 3441009)) (node (node (lf 1269787) (lf 8855401031261475225664) (lf 1269787) (lf 1269787)) (node (lf 5704884293) (lf 8191075027137100775446) (lf 5704884293) (lf 5704884293)) (lf 131957033582760) (lf 12214919222)) (node (node (lf 11476967587) (lf 1080983764853358682) (lf 11476967587) (lf 11476967587)) (node (lf 121509793849485) (lf 1044926384021225508) (lf 121509793849485) (lf 121509793849485)) (lf 7986798647) (lf 756690506016423964))) (node (node (node (lf 581639) (lf 810742497637990444) (lf 581639) (lf 581639)) (node (lf 11068316686594672459788) (lf 747672308155727880) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 48934106488855) (lf 8781623064364780814404) (lf 48934106488855) (lf 48934106488855)) (lf 3375437)) (node (node (lf 9731940489) (lf 8855473082258443518004) (lf 9731940489) (lf 9731940489)) (node (lf 171528109326376) (lf 6272631652368769122316) (lf 171528109326376) (lf 171528109326376)) (lf 1004422578034032798) (lf 3473789)) (node (node (lf 86322065875085) (lf 8265105227498765598796) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 1044939577221431318) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175177933) (lf 112159246549068)) (node (node (lf 99517413499043) (lf 15704342628) (lf 99517413499043) (lf 99517413499043)) (node (lf 5302214727) (lf 909818389160394790) (lf 5302214727) (lf 5302214727)) (lf 1007677) (lf 98966515908636))) (node (node (node (lf 1269899) (lf 8486457131592242069548) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 891787497708060680) (lf 7449468967) (lf 7449468967)) (node (lf 6510288983) (lf 8781623070961850581072) (lf 6510288983) (lf 6510288983)) (lf 3473751)) (node (node (lf 29139004465157) (lf 954863183272247350) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953575599) (lf 972854491231944716) (lf 12953575599) (lf 12953575599)) (lf 1859683) (lf 963862688294420520)) (node (node (lf 10805829783) (lf 8634085149367948017748) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 1044949472826228758) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 117656804687958)) (node (node (lf 127004935774371) (lf 118755510911024) (lf 127004935774371) (lf 127004935774371)) (node (lf 7583965263) (lf 7674737338654227218470) (lf 7583965263) (lf 7583965263)) (lf 3244303) (lf 8634085118581622439964)))) (node (node (node (node (lf 1597573) (lf 7822284270745919422504) (lf 1597573) (lf 1597573)) (node (lf 128104447402121) (lf 5534689829625983565832) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107619411) (lf 891820483057057840) (lf 6107619411) (lf 6107619411)) (lf 3244331)) (node (node (lf 7527046286980775231620) (lf 864790091213045812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1499315) (lf 8191246156226359771144) (lf 1499315) (lf 1499315)) (lf 120410684874907) (lf 3359079)) (node (node (lf 10805764233) (lf 7822338327135587500096) (lf 10805764233) (lf 10805764233)) (node (lf 5033746499) (lf 7453250299084138692628) (lf 5033746499) (lf 5033746499)) (lf 128108608413863) (lf 963869282075574283)) (node (node (lf 15100813469) (lf 1035945568885309526) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 891800691847594016) (lf 42336231399437) (lf 42336231399437)) (lf 2023651) (lf 131948912345099))) (node (node (node (lf 10000343173) (lf 8486511172588747358248) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 7969687068957837836296) (lf 1417261) (lf 1417261)) (node (lf 121510599237829) (lf 1044943977952362558) (lf 121510599237829) (lf 121510599237829)) (lf 3277113)) (node (node (lf 1695903) (lf 8265105214304626065460) (lf 1695903) (lf 1695903)) (node (lf 3691307031) (lf 7969660049559096819724) (lf 3691307031) (lf 3691307031)) (lf 1826911) (lf 3359091)) (node (node (lf 8043492070650799079562) (lf 8855446067257749012544) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289283) (lf 7969741119849947774998) (lf 117111747289283) (lf 117111747289283)) (lf 13355992209000575352874) (lf 1008911878707740736)) (node (node (lf 12013854883) (lf 128657491050586) (lf 12013854883) (lf 12013854883)) (node (lf 121509793800333) (lf 972867685371478052) (lf 121509793800333) (lf 121509793800333)) (lf 2023607) (lf 7895981168451274506268))) (node (node (node (lf 1630343) (lf 7822239236948668891180) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 7453232278088559411208) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 8781560015069509140550) (lf 119311441748167) (lf 119311441748167)) (lf 3539277)) (node (node (lf 14026940553) (lf 7527136373262611120182) (lf 14026940553) (lf 14026940553)) (node (lf 12752142490) (lf 7969732107153134878732) (lf 12752142490) (lf 12752142490)) (lf 1585320401457315872) (lf 774704900767711243)) (node (node (lf 990879889489084564) (lf 119860458373196) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5973270597) (lf 8191237156723686408214) (lf 5973270597) (lf 5973270597)) (lf 1957999) (lf 963886874261880843)) (node (node (lf 810742502202319010) (lf 131957099724906) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14027448523) (lf 7231979452087373643814) (lf 14027448523) (lf 14027448523)) (lf 1933532) (lf 100066027552796))) (node (node (node (lf 42334217805837) (lf 8486511174787770613804) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452267) (lf 127552476020744) (lf 16040452267) (lf 16040452267)) (lf 15101272279) (lf 3440987)) (node (node (lf 10537312389) (lf 963870382527004726) (lf 10537312389) (lf 10537312389)) (node (lf 12819292319) (lf 7453376395475658784780) (lf 12819292319) (lf 12819292319)) (lf 15772475619) (lf 1035920282332479528)) (node (node (lf 12819095707) (lf 1053958868151599188) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385788735498) (lf 7453223280784909303834) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 202317723467824) (lf 1080981567373705302)) (node (node (lf 8486285992611741450374) (lf 936856482887630916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 7969930279830390702118) (lf 7584096337) (lf 7584096337)) (lf 3227927) (lf 8634112140179386712092)))) (node (node (node (node (lf 1204363) (lf 105564391079976) (lf 1204363) (lf 1204363)) (node (lf 127554691580040) (lf 6124994647185017716744) (lf 127554691580040) (lf 127554691580040)) (node (lf 14295916691) (lf 972886377069330480) (lf 14295916691) (lf 14295916691)) (lf 3506477)) (node (node (lf 1187979) (lf 7822338320538517733428) (lf 1187979) (lf 1187979)) (node (lf 4094074917) (lf 7969903241739952013320) (lf 4094074917) (lf 4094074917)) (lf 990912328639266970) (lf 3391851)) (node (node (lf 14563942549) (lf 7896161332227578953792) (lf 14563942549) (lf 14563942549)) (node (lf 15235326147) (lf 7969876226739257507860) (lf 15235326147) (lf 15235326147)) (lf 8781695141208057757862) (lf 12080021515)) (node (node (lf 15100813457) (lf 8634112172065223917654) (lf 15100813457) (lf 15100813457)) (node (lf 1495237412451287052) (lf 8781505950983259668512) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1859763) (lf 15436144742))) (node (node (node (lf 11074117765) (lf 126455112319016) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898341) (lf 7674566185375712411656) (lf 33538124898341) (lf 33538124898341)) (node (lf 990910679573217428) (lf 7969885260326791331908) (lf 990910679573217428) (lf 990910679573217428)) (lf 3547567)) (node (node (lf 2214731789) (lf 8265123228703135580212) (lf 2214731789) (lf 2214731789)) (node (lf 4362526773) (lf 6272586616372495335436) (lf 4362526773) (lf 4362526773)) (lf 123710025195727) (lf 3252619)) (node (node (lf 15944730714125) (lf 8855473088855513284672) (lf 15944730714125) (lf 15944730714125)) (node (lf 112163408068740) (lf 882787994900496406) (lf 112163408068740) (lf 112163408068740)) (lf 1071986469458690250) (lf 1053947873035026443)) (node (node (lf 8338730055520019054755) (lf 1080987063388242016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707800064226900869260) (lf 7969876235535350530084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577798361) (lf 94568469331996))) (node (node (node (lf 11342585993) (lf 7822284272944942678060) (lf 11342585993) (lf 11342585993)) (node (lf 129753983254668) (lf 1044926382142177288) (lf 129753983254668) (lf 129753983254668)) (node (lf 8191327264458147414166) (lf 8781587036667273412678) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3391829)) (node (node (lf 10134659219) (lf 7822338321638029361206) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 7305676342096147333132) (lf 4362575917) (lf 4362575917)) (lf 123710025113761) (lf 85768618082315)) (node (node (lf 4228128799) (lf 126457528238156) (lf 4228128799) (lf 4228128799)) (node (lf 5973270537) (lf 7969885235038023893014) (lf 5973270537) (lf 5973270537)) (lf 132507192090799) (lf 116554944118795)) (node (node (lf 810742502202318980) (lf 693631316683603980) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13893198023) (lf 7969849215037097885734) (lf 13893198023) (lf 13893198023)) (lf 3383707) (lf 8855301932278463594524))) (node (node (node (lf 95117487743109) (lf 8634112148975479734316) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 7674701293364533772296) (lf 62125695672361) (lf 62125695672361)) (lf 15101272277) (lf 3375457)) (node (node (lf 14295408773) (lf 8265123229802647207990) (lf 14295408773) (lf 14295408773)) (node (lf 4362592289) (lf 1044946173620207628) (lf 4362592289) (lf 4362592289)) (lf 15772442787) (lf 11275427880)) (node (node (lf 14966841503) (lf 8855473099850629562452) (lf 14966841503) (lf 14966841503)) (node (lf 129206375243971) (lf 7453250302382673575962) (lf 129206375243971) (lf 129206375243971)) (lf 132507057856721) (lf 1053962166686400523)) (node (node (lf 1384489) (lf 972886379418288198) (lf 1384489) (lf 1384489)) (node (lf 123709085573325) (lf 1044953871946547238) (lf 123709085573325) (lf 123709085573325)) (lf 3473693) (lf 6641602578033813061672))))) (node (node (node (node (node (lf 286725) (lf 8264952085320225423400) (lf 286725) (lf 286725)) (node (lf 26940786663433) (lf 6051162634893771505672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1008921229322190992) (lf 7969885246033140170794) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244321)) (node (node (lf 112710479093893) (lf 8264961099116549947444) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491159056) (lf 7969876220142187741192) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 12765696389844703002650) (lf 3514795)) (node (node (lf 10256777044239291965446) (lf 1053942375477182518) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11806208975238779502624) (lf 7969669061156398088212) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 1892455) (lf 1008900880973791243)) (node (node (lf 10625756950164884652048) (lf 8265123247394833252438) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8634004080183119200394) (lf 8781559990880253329434) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1007715) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 7896161319033439420456) (lf 1597603) (lf 1597603)) (node (lf 11611234467) (lf 7674521149379438624776) (lf 11611234467) (lf 11611234467)) (node (lf 8043744303020015894674) (lf 127557845057584) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3424565)) (node (node (lf 1302667) (lf 7896161325630509187124) (lf 1302667) (lf 1302667)) (node (lf 99517816152213) (lf 8191327221019652587528) (lf 99517816152213) (lf 99517816152213)) (lf 15101305045) (lf 3285391)) (node (node (lf 118757323341960) (lf 8265105220901695832128) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235375299) (lf 7010483406417541988374) (lf 15235375299) (lf 15235375299)) (lf 132506789404841) (lf 100064618643510)) (node (node (lf 2885984291) (lf 8634085152666482901082) (lf 2885984291) (lf 2885984291)) (node (lf 114912724082829) (lf 747687701318516772) (lf 114912724082829) (lf 114912724082829)) (lf 958517) (lf 6346436651858344083484))) (node (node (node (lf 73735) (lf 7822230229749414133804) (lf 73735) (lf 73735)) (node (lf 11068316686594672508964) (lf 7674584199774221926408) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 48934106587159) (lf 1044949475913236548) (lf 48934106587159) (lf 48934106587159)) (lf 3490121)) (node (node (lf 3288604689) (lf 1035926877187637300) (lf 3288604689) (lf 3288604689)) (node (lf 171528109342772) (lf 6272613637970259607564) (lf 171528109342772) (lf 171528109342772)) (lf 1008928926708973726) (lf 3391869)) (node (node (lf 10478020867438799912972) (lf 8634031101774372962380) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 6912925767) (lf 7305766419586253045782) (lf 6912925767) (lf 6912925767)) (lf 16175177963) (lf 963882479503720524)) (node (node (lf 55528894341157) (lf 131956428636256) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465223) (lf 8191327236412815376420) (lf 5436465223) (lf 5436465223)) (lf 1900760) (lf 810733701544968220))) (node (node (node (lf 352267) (lf 105564659515436) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 7674611221371986198536) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 8191291228506517274698) (lf 1777753) (lf 1777753)) (lf 3359063)) (node (node (lf 14161207443) (lf 112162400469046) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1044928581433901068) (lf 1564735) (lf 1564735)) (lf 1013431976714698912) (lf 774711497837576203)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (node (lf 1477229061658427460) (lf 7969903249436533407766) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 1080995317645164718) (lf 14227767307)) (node (node (lf 88859811084653856798556166) (lf 90168208261156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040845519) (lf 7969876236634862157862) (lf 16040845519) (lf 16040845519)) (lf 3195149) (lf 116558702215196)))) (node (node (node (node (lf 1138821) (lf 8264961092519480180776) (lf 1138821) (lf 1138821)) (node (lf 2751766537) (lf 7453115184498247565320) (lf 2751766537) (lf 2751766537)) (node (lf 1728595) (lf 891817184522125360) (lf 1728595) (lf 1728595)) (lf 3260711)) (node (node (lf 7526974222789667537028) (lf 7822284277342989189172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482931) (lf 7453376393276635529224) (lf 1482931) (lf 1482931)) (lf 121510733373595) (lf 3457381)) (node (node (lf 10805764245) (lf 126456051843126) (lf 10805764245) (lf 10805764245)) (node (lf 12953567392) (lf 7305658332095684329492) (lf 12953567392) (lf 12953567392)) (lf 128108608643271) (lf 11543830572)) (node (node (lf 15100813471) (lf 8634085150467459645526) (lf 15100813471) (lf 15100813471)) (node (lf 1679437) (lf 7305658338692754096160) (lf 1679437) (lf 1679437)) (lf 811059) (lf 126452897726564))) (node (node (node (lf 2483101701) (lf 8265105207707556298792) (lf 2483101701) (lf 2483101701)) (node (lf 15772016811) (lf 7231817306008113594376) (lf 15772016811) (lf 15772016811)) (node (lf 12544308436063486623764) (lf 7674737351848366751806) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178809)) (node (node (lf 1433735) (lf 8634031088580233429044) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 6124985642184786214924) (lf 1499191) (lf 1499191)) (lf 14832803997) (lf 3457393)) (node (node (lf 10537361555) (lf 117660629778496) (lf 10537361555) (lf 10537361555)) (node (lf 6778626117) (lf 7305649325995941199894) (lf 6778626117) (lf 6778626117)) (lf 1925227) (lf 12214255627)) (node (node (lf 12013838499) (lf 14630551642) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301381) (lf 7453250307880231714852) (lf 121510062301381) (lf 121510062301381)) (lf 7986667575) (lf 92369446043676))) (node (node (node (lf 1122439) (lf 8486313016404165951532) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 7010510420318724866056) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 7674755370644922777670) (lf 52232641372183) (lf 52232641372183)) (lf 3440973)) (node (node (lf 10805715085) (lf 126455917625396) (lf 10805715085) (lf 10805715085)) (node (lf 12819259563) (lf 7305649320498383061004) (lf 12819259563) (lf 12819259563)) (lf 1843297) (lf 3506557)) (node (node (lf 121506572230805) (lf 8634040108973627719756) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 7305793441184017317910) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16175177901) (lf 112156897542155)) (node (node (lf 99517413531813) (lf 16107044964) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989323) (lf 972868784883105830) (lf 6375989323) (lf 6375989323)) (lf 958525) (lf 7084369465202851627036))) (node (node (node (lf 1400971) (lf 116559775957036) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 909801896485978120) (lf 7449600047) (lf 7449600047)) (node (lf 6510288981) (lf 8781650092559614853200) (lf 6510288981) (lf 6510288981)) (lf 3490135)) (node (node (lf 46732801187861) (lf 8855392018564662329398) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 7453340366678639755276) (lf 12953575583) (lf 12953575583)) (lf 6913040483) (lf 1008898684568207400)) (node (node (lf 12819112095) (lf 8855446078252865290324) (lf 12819112095) (lf 12819112095)) (node (lf 58829979623499) (lf 8781587010278994346006) (lf 58829979623499) (lf 58829979623499)) (lf 202317723713616) (lf 117654455762955)) (node (node (lf 127005875314855) (lf 972881980969123902) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223437) (lf 7969885243834116915238) (lf 6510223437) (lf 6510223437)) (lf 3260687) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 7896071247040891846696) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 7231790284410349322248) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430150867) (lf 936856480001851440) (lf 14430150867) (lf 14430150867)) (lf 3375405)) (node (node (lf 139275) (lf 8633941016587685855284) (lf 139275) (lf 139275)) (node (lf 1466531) (lf 1044943974328483848) (lf 1466531) (lf 1466531)) (lf 999920078253867210) (lf 3408231)) (node (node (lf 14563942551) (lf 918839883811356736) (lf 14563942551) (lf 14563942551)) (node (lf 13356277955) (lf 972858889278455828) (lf 13356277955) (lf 13356277955)) (lf 135805726941383) (lf 98962757812235)) (node (node (lf 106113677893777) (lf 1053959967663226966) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535388872717) (lf 972865486348222496) (lf 44535388872717) (lf 44535388872717)) (lf 2023635) (lf 1106020))) (node (node (node (lf 11074084997) (lf 123156577386536) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 6125039683181291503624) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 7969930293024530235454) (lf 119311307415701) (lf 119311307415701)) (lf 3244351)) (node (node (lf 1695919) (lf 963869283015376948) (lf 1695919) (lf 1695919)) (node (lf 1107989974220161190) (lf 7231799293808627335180) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690034775) (lf 3424627)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 8191102048734865047574) (lf 117111747289221) (lf 117111747289221)) (lf 13355992207350703931434) (lf 105562176782400)) (node (node (lf 15235080355) (lf 131956025983066) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 127554355068964) (lf 130305886822541) (lf 130305886822541)) (lf 16577781975) (lf 774704904525938716))) (node (node (node (lf 1122313) (lf 7896026213243641315372) (lf 1122313) (lf 1122313)) (node (lf 95119165653132) (lf 7674593206973476683784) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415303) (lf 7969930297422576746566) (lf 135804250415303) (lf 135804250415303)) (lf 3211601)) (node (node (lf 14027071633) (lf 8265006136212335362102) (lf 14027071633) (lf 14027071633)) (node (lf 12752076954) (lf 7453232280287582666764) (lf 12752076954) (lf 12752076954)) (lf 1585320401457250336) (lf 954848888546885643)) (node (node (lf 990879889489084556) (lf 123158993305676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294601) (lf 1044942875756363798) (lf 4765294601) (lf 4765294601)) (lf 62129856929895) (lf 981901273039798283)) (node (node (lf 774711505958748292) (lf 666607519896076296) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14027448519) (lf 7305766428382346068006) (lf 14027448519) (lf 14027448519)) (lf 3318163) (lf 7822284264148849655836))) (node (node (node (lf 80999653353768227677749252) (lf 123156845821996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 1071931485487235080) (lf 12819226791) (lf 12819226791)) (lf 15101272279) (lf 3490139)) (node (node (lf 12147990677) (lf 8634040096878999814198) (lf 12147990677) (lf 12147990677)) (node (lf 864796144030826654) (lf 7674737324360576057356) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007363) (lf 1080956278606266408)) (node (node (lf 14966579355) (lf 1080980466318475348) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 7453232287984164061210) (lf 120410416455883) (lf 120410416455883)) (lf 132507192107241) (lf 14362402902)) (node (node (lf 8486322021408760414342) (lf 972885279906660420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 8191291208715307974694) (lf 6510223377) (lf 6510223377)) (lf 3277079) (lf 126454307012636)))) (node (node (node (node (lf 1335435) (lf 7822338313941447966760) (lf 1335435) (lf 1335435)) (node (lf 127554691563656) (lf 675614714117668872) (lf 127554691563656) (lf 127554691563656)) (node (lf 14698602707) (lf 999907975236206640) (lf 14698602707) (lf 14698602707)) (lf 3522861)) (node (node (lf 1187975) (lf 8486421107193269551156) (lf 1187975) (lf 1187975)) (node (lf 4094074901) (lf 7969930263337716285448) (lf 4094074901) (lf 4094074901)) (lf 15101305051) (lf 3441003)) (node (node (lf 14563844233) (lf 8265096213702441074752) (lf 14563844233) (lf 14563844233)) (node (lf 13624729795) (lf 7969885233938512265236) (lf 13624729795) (lf 13624729795)) (lf 9076843046387410583718) (lf 12080734260)) (node (node (lf 15101075617) (lf 8855473100950141190230) (lf 15101075617) (lf 15101075617)) (node (lf 1495239061920055308) (lf 7305793446681575456800) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1728691) (lf 15435874315))) (node (node (node (lf 13221601413) (lf 128654135607336) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 6125057697579801018376) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 1044943978355015748) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162439)) (node (node (lf 3288473613) (lf 119858847760436) (lf 3288473613) (lf 3288473613)) (node (lf 3691421737) (lf 7305604284502109274124) (lf 3691421737) (lf 3691421737)) (lf 123710025195679) (lf 3449251)) (node (node (lf 18143888187405) (lf 126456722931776) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 891795194289455126) (lf 116561454579844) (lf 116561454579844)) (lf 1071986469458690218) (lf 1080969472745799744)) (node (node (lf 1351717) (lf 15033204832) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 8191237164420267802660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16510681304) (lf 7084360458003596869660))) (node (node (node (lf 756683911430455428) (lf 7896071249239915102252) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 8781397851398063046664) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 8191327255104513048646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3424597)) (node (node (lf 10403094675) (lf 918834386253217846) (lf 10403094675) (lf 10403094675)) (node (lf 4362575901) (lf 7453250294686092181516) (lf 4362575901) (lf 4362575901)) (lf 123709890961617) (lf 1053928081825431563)) (node (node (lf 6375612447) (lf 128656551526476) (lf 6375612447) (lf 6375612447)) (node (lf 5973352517) (lf 8191246163922941165590) (lf 5973352517) (lf 5973352517)) (lf 131407411994799) (lf 1035944471588290644)) (node (node (lf 30239724216359) (lf 882782501033508876) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 8191210143922015158310) (lf 14966972619) (lf 14966972619)) (lf 3178761) (lf 105563585773596))) (node (node (node (lf 112709673787525) (lf 126455380754476) (lf 112709673787525) (lf 112709673787525)) (node (lf 62126769446957) (lf 7969849198544423469064) (lf 62126769446957) (lf 62126769446957)) (lf 1777877) (lf 3408225)) (node (node (lf 14295670933) (lf 119858981978166) (lf 14295670933) (lf 14295670933)) (node (lf 35738356162593) (lf 8781559983183671934988) (lf 35738356162593) (lf 35738356162593)) (lf 1603345245797105732) (lf 864785690750451723)) (node (node (lf 1318945) (lf 126458065109076) (lf 1318945) (lf 1318945)) (node (lf 129207314784459) (lf 7674611231267590848538) (lf 129207314784459) (lf 129207314784459)) (lf 132507124990184) (lf 14630838362)) (node (node (lf 26940786663461) (lf 972891876976427088) (lf 26940786663461) (lf 26940786663461)) (node (lf 132505178595533) (lf 972870983906361386) (lf 132505178595533) (lf 132505178595533)) (lf 3490077) (lf 7084324435803647606824))))) (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (node (lf 2751782921) (lf 6272523563778688778248) (lf 2751782921) (lf 2751782921)) (node (lf 1080978823360118928) (lf 8781541985277836836906) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277089)) (node (node (lf 112711552835717) (lf 819754094939258932) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 8191237149027105013768) (lf 1466419) (lf 1466419)) (lf 12765696389844702937114) (lf 3375461)) (node (node (lf 14429708439) (lf 1080963973644058678) (lf 14429708439) (lf 14429708439)) (node (lf 12953567392) (lf 7969687075554907602964) (lf 12953567392) (lf 12953567392)) (lf 61029808136231) (lf 94564711235595)) (node (node (lf 10625756967207516225552) (lf 8855419057754612645974) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8634058124478226456714) (lf 7969930273233320935450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1007699) (lf 1053965465221333003))) (node (node (node (lf 7158066364012550996100) (lf 8265096200508301541416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 7969669054559328321544) (lf 129204227498147) (lf 129204227498147)) (node (lf 1744981) (lf 7305793463174249873470) (lf 1744981) (lf 1744981)) (lf 3473717)) (node (node (lf 1433739) (lf 8265096207105371308084) (lf 1433739) (lf 1433739)) (node (lf 12148162724) (lf 1044953869933281288) (lf 12148162724) (lf 12148162724)) (lf 15101305037) (lf 3375473)) (node (node (lf 118757994446984) (lf 8486466149786613104704) (lf 118757994446984) (lf 118757994446984)) (node (lf 8338874188302428700867) (lf 7231844335302459260950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15638257833) (lf 1035927978913873974)) (node (node (lf 2886000675) (lf 123159932829786) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871749) (lf 7305658340891777351716) (lf 130305886871749) (lf 130305886871749)) (lf 2023543) (lf 6715371533333206204444))) (node (node (node (lf 188423) (lf 7896017206044386557996) (lf 188423) (lf 188423)) (node (lf 11068316686594672508940) (lf 7969732104954111623176) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 52232775721031) (lf 8191327254005001420868) (lf 52232775721031) (lf 52232775721031)) (lf 3195211)) (node (node (lf 5436088337) (lf 1053941275965554740) (lf 5436088337) (lf 5436088337)) (node (lf 171527438237736) (lf 7453205258689818394636) (lf 171527438237736) (lf 171527438237736)) (lf 1008928926708908190) (lf 3416479)) (node (node (lf 88521223397525) (lf 8855392030659290234956) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 7969849206241004863510) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906726093) (lf 963882476215304203)) (node (node (lf 95119098552483) (lf 1080990361923141732) (lf 95119098552483) (lf 95119098552483)) (node (lf 6376005711) (lf 882796790993518630) (lf 6376005711) (lf 6376005711)) (lf 1007723) (lf 8633886960198017777692))) (node (node (node (lf 614411) (lf 8633995055385167888428) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 7969759126551875895304) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 8191327260602071187536) (lf 53332287348821) (lf 53332287348821)) (lf 3408215)) (node (node (lf 14161240211) (lf 7896161326730020814902) (lf 14161240211) (lf 14161240211)) (node (lf 11732417495893667069982) (lf 909804095509233676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1013431976446263456) (lf 819747500218302504)) (node (node (lf 6375858207) (lf 8855419056655101018196) (lf 6375858207) (lf 6375858207)) (node (lf 1477229060987322376) (lf 7969930271034297679894) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 1076488969238724782) (lf 1008923973335646294)) (node (node (lf 96218610196643) (lf 936839990213214246) (lf 96218610196643) (lf 96218610196643)) (node (lf 8781650092566125297862) (lf 8191237165519779430438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244301) (lf 8265105201110486532124)))) (node (node (node (node (lf 1204357) (lf 819747497869492264) (lf 1204357) (lf 1204357)) (node (lf 3288670217) (lf 7674476113383164837896) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 972881979022753840) (lf 5839167571) (lf 5839167571)) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 7896071253637961613364) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 7674737322161552801800) (lf 12148170915) (lf 12148170915)) (lf 122610245066907) (lf 3506533)) (node (node (lf 10134659209) (lf 128655075131446) (lf 10134659209) (lf 10134659209)) (node (lf 1581216) (lf 7453232284685629177876) (lf 1581216) (lf 1581216)) (lf 131407277777095) (lf 11543085067)) (node (node (lf 10805813393) (lf 8855446079352376918102) (lf 10805813393) (lf 10805813393)) (node (lf 44535388921925) (lf 7453232291282698944544) (lf 44535388921925) (lf 44535388921925)) (lf 679987) (lf 128649974808587))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (node (lf 15771984035) (lf 7305604282303086018568) (lf 15771984035) (lf 15771984035)) (node (lf 12544308434414017740820) (lf 7969885257028256448574) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211577)) (node (node (lf 1695879) (lf 8855392017465150701620) (lf 1695879) (lf 1695879)) (node (lf 4228309031) (lf 6272559594774731063308) (lf 4228309031) (lf 4228309031)) (lf 14832738461) (lf 3482023)) (node (node (lf 14698127515) (lf 119859653066816) (lf 14698127515) (lf 14698127515)) (node (lf 6778691653) (lf 7231871356900223533078) (lf 6778691653) (lf 6778691653)) (lf 61030076604459) (lf 954868683179196480)) (node (node (lf 15235063971) (lf 8634112174264247173210) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 7969759141945038684196) (lf 130306155323589) (lf 130306155323589)) (lf 2023655) (lf 6641602571436743295004))) (node (node (node (lf 1237127) (lf 8633886968994110799916) (lf 1237127) (lf 1237127)) (node (lf 130303739125925) (lf 7231871349203642138632) (lf 130303739125925) (lf 130303739125925)) (node (lf 103367511432038939215151174) (lf 7969903275824812474438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3457357)) (node (node (lf 14026940557) (lf 128654940913716) (lf 14026940557) (lf 14026940557)) (node (lf 12819194011) (lf 7453223273088327909388) (lf 12819194011) (lf 12819194011)) (lf 53332689952801) (lf 3539325)) (node (node (lf 88521223348365) (lf 117661435084876) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035945575865442438) (lf 7674728322658879438870) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15906480301) (lf 1053954470104891403)) (node (node (lf 99517145063557) (lf 128658296356966) (lf 99517145063557) (lf 99517145063557)) (node (lf 6375989319) (lf 999890383049981990) (lf 6375989319) (lf 6375989319)) (lf 208915397509180) (lf 7822239228152575868956))) (node (node (node (lf 1663115) (lf 117659287601196) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 936823494652854280) (lf 11745452199) (lf 11745452199)) (lf 14564384981) (lf 3359067)) (node (node (lf 12147925139) (lf 116560447045686) (lf 12147925139) (lf 12147925139)) (node (lf 106115691372719) (lf 7674728317161321299980) (lf 106115691372719) (lf 106115691372719)) (lf 7181475939) (lf 92368037249064)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (node (lf 99739700883462732043010058) (lf 8781623039076013375510) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 202317723713584) (lf 1035945571099918422)) (node (node (lf 127005875298467) (lf 972881981371777086) (lf 127005875298467) (lf 127005875298467)) (node (lf 7583965261) (lf 8191246172719034187814) (lf 7583965261) (lf 7583965261)) (lf 3293455) (lf 1053928081826021404)))) (node (node (node (node (lf 1335431) (lf 8265006128515753967656) (lf 1335431) (lf 1335431)) (node (lf 92919873962120) (lf 7305577260705321746440) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698586323) (lf 972885277557686320) (lf 14698586323) (lf 14698586323)) (lf 3440941)) (node (node (lf 253963) (lf 8855301945472603127860) (lf 253963) (lf 253963)) (node (lf 1466515) (lf 8781541966586139164680) (lf 1466515) (lf 1466515)) (lf 999920078253867162) (lf 3457383)) (node (node (lf 14563860617) (lf 8486421113790339317824) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 7969849205141493235732) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394310) (lf 1035926879402246196)) (node (node (lf 123708011454621) (lf 1080981565830103126) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920104516) (lf 7305766425083811184672) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2023603) (lf 819211))) (node (node (node (lf 13221568645) (lf 1053934678895788072) (lf 13221568645) (lf 13221568645)) (node (lf 33538393350187) (lf 7231844327605877866504) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510330671253) (lf 8191327250706466537534) (lf 121510330671253) (lf 121510330671253)) (lf 3408193)) (node (node (lf 7600842271574581133446) (lf 8855401024664405458996) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1107989974220161174) (lf 7969669056758351577100) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332690001951) (lf 3473779)) (node (node (lf 18143888236565) (lf 1035933474257403968) (lf 18143888236565) (lf 18143888236565)) (node (lf 116561924366530) (lf 1044926383081701398) (lf 116561924366530) (lf 116561924366530)) (lf 130307900137643) (lf 105559827677195)) (node (node (lf 12013887651) (lf 1035951066443448416) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 7453340379872779288612) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577781943) (lf 8486276978811053899804))) (node (node (node (lf 9740061023700435124228) (lf 100067101294636) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303844) (lf 7969741112153366380552) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804653068487) (lf 8191291226307494019142) (lf 135804653068487) (lf 135804653068487)) (lf 3244369)) (node (node (lf 1543675923) (lf 864791190724673590) (lf 1543675923) (lf 1543675923)) (node (lf 11946770586) (lf 7969741114352389636108) (lf 11946770586) (lf 11946770586)) (lf 1585320401054597152) (lf 963856087935844363)) (node (node (lf 990878240020267148) (lf 1053954470105088076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973352519) (lf 8781532967083465801750) (lf 5973352519) (lf 5973352519)) (lf 62129856897071) (lf 1008922873824018516)) (node (node (lf 810740302977712260) (lf 882780302010253320) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14966989007) (lf 7453340380972290916390) (lf 14966989007) (lf 14966989007)) (lf 3416479) (lf 864776897073512476))) (node (node (node (lf 81000834017446539126980612) (lf 1053936877919043628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 7231979435594699227144) (lf 16040583343) (lf 16040583343)) (lf 1777879) (lf 3539291)) (node (node (lf 14295474325) (lf 8855401025763917086774) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 7969885229540465754124) (lf 1581121) (lf 1581121)) (lf 15504007331) (lf 11275395112)) (node (node (lf 12819095703) (lf 14227898452) (lf 12819095703) (lf 12819095703)) (node (lf 129206509478091) (lf 7231889373497756303386) (lf 129206509478091) (lf 129206509478091)) (lf 132507192107217) (lf 14362001419)) (node (node (lf 8486322024707362447494) (lf 936857582399258694) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7583965201) (lf 1044949473899970598) (lf 7583965201) (lf 7583965201)) (lf 3293463) (lf 128653330300956)))) (node (node (node (node (lf 1597579) (lf 918826689671823400) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 7010438362724686807048) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 972891874627551280) (lf 14430134467) (lf 14430134467)) (lf 3178801)) (node (node (lf 1302673) (lf 8633995059783214399540) (lf 1302673) (lf 1302673)) (node (lf 3557072917) (lf 8191291192222633558024) (lf 3557072917) (lf 3557072917)) (lf 14832853205) (lf 3457387)) (node (node (lf 14563942537) (lf 8486457142587358347328) (lf 14563942537) (lf 14563942537)) (node (lf 14161600707) (lf 7969930269934786052116) (lf 14161600707) (lf 14161600707)) (lf 9076870068535266164902) (lf 954863185621057590)) (node (node (lf 8265006124671624773776) (lf 126458199326806) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 114912724082885) (lf 7674728328156437577760) (lf 114912724082885) (lf 114912724082885)) (lf 135255098540210) (lf 1080992560946429963))) (node (node (node (lf 11074183301) (lf 131952670539816) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 738665108900970504) (lf 33538124898317) (lf 33538124898317)) (node (lf 990909030104334484) (lf 8781541999571487998020) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211591)) (node (node (lf 2214731785) (lf 8486511179185817124916) (lf 2214731785) (lf 2214731785)) (node (lf 4362526761) (lf 7453178237092054122508) (lf 4362526761) (lf 4362526761)) (lf 122610245099727) (lf 3187075)) (node (node (lf 10478020867438799962132) (lf 128655746220096) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 116561924366468) (lf 972859988790083606) (lf 116561924366468) (lf 116561924366468)) (lf 1071986469458493610) (lf 12886007872)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (node (lf 8707854107422429315212) (lf 7674737337554715590692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2015464) (lf 7527082315773431414812))) (node (node (node (lf 1138699) (lf 8265006130714777223212) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 7231889363602151653384) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 1044953874094030918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3473749)) (node (node (lf 12013707411) (lf 8486421108292781178934) (lf 12013707411) (lf 12013707411)) (node (lf 4094074925) (lf 7674611223571009454092) (lf 4094074925) (lf 4094074925)) (lf 123709890896033) (lf 1080949679992307723)) (node (node (lf 2080595991) (lf 131955086458956) (lf 2080595991) (lf 2080595991)) (node (lf 5436383241) (lf 1044943975268007958) (lf 5436383241) (lf 5436383241)) (lf 1080995317913796814) (lf 1053958868151468043)) (node (node (lf 56628540153895) (lf 909804098797781004) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 1044939578295173158) (lf 16040714443) (lf 16040714443)) (lf 3227913) (lf 112160655638556))) (node (node (node (lf 95118293082253) (lf 128654404042796) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446953) (lf 7305793433487435923464) (lf 62126769446953) (lf 62126769446953)) (lf 1843417) (lf 3440993)) (node (node (lf 7822230220957683957892) (lf 1008906378800791606) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575921) (lf 7969930265536739541004) (lf 4362575921) (lf 4362575921)) (lf 1603345245797105700) (lf 918828887084204043)) (node (node (lf 53328528793629) (lf 8855491114249139077204) (lf 53328528793629) (lf 53328528793629)) (node (lf 120410416439491) (lf 7453376403172240179226) (lf 120410416439491) (lf 120410416439491)) (lf 132507124990160) (lf 14630469643)) (node (node (lf 2751782949) (lf 127557308473424) (lf 2751782949) (lf 2751782949)) (node (lf 132506252353741) (lf 7305793452179133595690) (lf 132506252353741) (lf 132506252353741)) (lf 3522845) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p21350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349e27985409a4b156405b460381b6042a2f2c5e50c05348e01a805c9a430c6419e4d1f87ca1af2651c277194534762a285409a370f841a44cb19962099a68cc4ab0875345e1ea84049a2b15ec2e94cb7804a0cea35ec2770ac913161f184c48c271af43094cb58c72173a658c60d0c660b0a638c35715191b4613b82f48cdb19b42c846cf8196017218dc3150679088e2a48258834b019411a81a504450c6618d83190b3d094e12985d28d37015c34d8d008d9b194436546bd8c16099a111c25f0445076e02481da8d77014c65a42a580820a92230c0f908c11ad60358cb08bdb01342f6407780c201da359c363196d015e02280568a67171c29945358b8e14d2298c5c70a61121e2e484868907172424145018b4214020f1c04903c501d6030807486e3019c1b8434780960d1a0f2c04903c9040e0238102820b011c082436f80ce0dba357c3f1072d0a8e2d282a28863168c218442f8b4610ba216c5a308590dce03383728913172424444858b921212215c5a308551a2e16d8c708a07168428144fd8b4213f227fc5a109fd1a1635e86b48cd31af4334463b8d7a1a2a318c6bb0c6118e631d86388c5718ec315461d8c7618722ffc63b0bfd1a0e34286828ceb1a1433a466d8d0a19b2330c6850cc1194634286508c8b1a1432245fd8d0a17f234fc6af0d3d1a5e35786968c9f1abc32746438d5e190a346c6af0d191a9636886b28d331b4434c46938da21a4a319c6a50c65181e35286068b9f1b3c2e746cb8d9a173a35cc6cb0b9d164635c85908d6f1adc2c846b38d661642302c0bf008a1812133c04904cd340606c80471a011b1e2e486c699e316c4678440b80da102a647c053191d327606a8c9c870701bc1c1409380d2024a047c069011d07c602881f0870b01bc1c2438980de0e220fcc05103f107d602881f483e701440f941f780a207da118c06d04610d2e029834a8217013c085408d80d20232045c06901150246034809081cf01ac073413380d604ca1a6c05306990d3e029834e8693014c1a445bd8b5e16f2653c31d194d31de0698c968c23014463b42238c22088a302c60500ad344e27c80269a23151c2e946198d5e186267fc54f04ad001e1028006898f131c2648cfd883a126a65cc0d5080d1b06011800f06790176026805c8cf3037401346478352075231fc2730acd17b6292805c813317b404c460f87222392300c2fd0305099e1338cfc8bef18fc2f5c6c10c8d0e1e03783868bc702642f58102871701bc1c545df833a0c3203bc02900ed076e0ed81e4800f030400140058bbe1882001c045000619e430781e3000e001467f4003808a178c2fb8002830f026430081868c0b18140c145e78bbe179a363c413096a1212110c065044119c636386708cb71b1c32d46118c2232e4140414f819a053a67cc09f014a33e2305c6bb0c15181630285df8d76177a2f2c6c10bc932162c885cf190a1aca687c4ff0bdf16442f78686995732ac27f46c98d92173a686c197061d342e089830e9a130f7426545f3805202e42f44101808e17ca001c0570006040264bc035192d341e06c85f29a0b01bc35fc3d3016d17ce35f80988bd717cc35d85ea8d7f17b42fa8100829f01a40a78cf88be31afc2f845e980ae02642f485dc9a0706441874d0182be0402304c6bf0c1118f635f863c8c0317a43004cff8202015c34dc5f10d7e17722f7c6d10d651756363869a83b7183c04c85d50bdd074e0e9801103b533f60d381e299f70a0430fc0990c3e17a635f85e899f300e40454cf780a209d40d481f099eb014413a81a903e51ab62b785d98bb21ab2679c19d061d33c623785c0836b06cc0da859e998712bc6614cef88fa1702676c1090571199607a86c48bb719942ed86c38d86173a675cce509a133762d48345089d1b1614582a889ab173c26a8cdd0d8933a62d985c099cf134c672c67d0baf175c36285ce99c700ec0ea4ce181ea337e14682a899bb1b1c33e4471882a11c4654c4ad01ee10ea312c5cf1952189266dc28d01fa0aa266cc4a10ba5335e2d884770b811ad635a859099ab17e432ec6bd0cb9334e2918cd18b5e16fa667c6590cdf1b4433745bd8a4616f2666c44f19971964664c6d10cc9331e16982d5052a08c2662c6bd0c49330e0ca808102a9102e13782308807100c051840a9983168c234840f085506b60d681ab05ad32fe16982d7197b01b40d58271046132ee03783db063a0e2a65cc6bf0c3d32de1ab8a948b6b014c1a585b5069117d635285f4996b0d2c286c50d0a22167a659c28d054d32c603682d6995f02a40578026995b16842818cab8b9e1a2c654c6bd0d91329e02983db069132962d884c299470f9405b445d8b26166422e4ca18b5e170a152c02306320c6c07f82a50b3d327e2a785d2993b136c64dc3d708113266058819e992f013410a805c88c303bc0e5802688b711842ca845a992b137c2e94c9180de0c5c64844c580a60c541a544c3898a02cc2614c93809a034c02e4c91873e0f4c1c14c8f87aa0d22646c54f191712bc2e94c898b920db42418c878b9e19bc642c6d10d851a263638688990717241228c818b9e186435786ca98ff153c63ec4a70ba531ee23f85c081cf039c099441b8832106c0134c7984fa15ca63bc1b104de07e263ac5c9096a104c2414c7388d60fb46374c7184fa0912637c34506c9) (ReplayFast.packedGroup 6 0x64005833c9557014c0268c6306b22aaa5aec5b10b7d1b9e373866b00a601345de8aa506b2317237ac3f30de92966207842a8dcf19ac5de85c1009e014c22d85b314b20d8c3734a598e420d5c5ae4a298b66388a3b7c6eb0e42077c3b7475d815e02ac2d884c88dcf014c027804d154a28a42258a928cd719ac0298051009e01345de845b0dce2a945148a5915260acc2258ce90e411b9e33585c10cd62ef4027805308b602bc04e85af0b6617145e786e70a5210243ae8b690e4d1b9e37586e70de60d145ae4bcf80a2081c1078bce977b02bc0558d7f09911e36057809d080a336438bc0af013a10242a584048cd711dc38b8e21015e02ac0298051009a13243ae85290cd629645f78bcf041e387a335ce210e2e02ac05784c90eba14a428284650f1a37a423e866a8f1b014c0268a9f18ae081c70f475d8a0a02bc056809d00a60144204856517ea315c2838c6c8e2f38842dd80af01560274029804d0032002c23e8477099238ac38b8409153e315c19e835518851c5e00c800b002e14a429186f30e4e1d743c6833d1c460cbc0eb871703862ef2715c0af013a0144027801900162da420485230eba1e3419e832f17ce0acc5a94b6980a2013c5b44e2188ee11f42328e2919a238ac71087269c5702ac057847709922d742df85af0f360d143ba4b5d80a601440278b5d05662fba714c5b30b7d389e251812f02a5389625185d29997332c2154e2380a2013c14582b89c431c8c390867b0e3d387e1a286ea9c3b0cbc5f04a75949e083c5e3466b8032002c19e804d0cd61d743c686f3065e080c1038a688cd701343358507068a1bac101820714e919ae70e86eb0dd21bbc207832f19ba0d94321866a9c3b014c0268203040e29aa6b3ce071acd19b62d4866d19b919ee2078cdd09a2332433d4e1b80a60144026801900162fac52a8355067a2f8a5b4cbf505662da26f4c0af013a37a21c1c48d0705076e13081da9c3316642ce81ba9c2f0a4c1694e15895a10e200fc0130032007c012841b0879384e20f83250b3d384604e809b062e01040134e0f865e383627784fc9c170cb427e4e0982da36ca703c46d1aef0cbc6bb44298b1610a42804e058d5215ca6fdc2e31bf5380e2e8815502a600e40474e0186fa0efa6ffc4ed09fa0e5c6fec6510d1d37ee0398df98d72193c1ce46af8d9a1aba6fbc14519aa10ba6fac03d0125349e037806d1a4d1aae31d86aa84ab01a4036825489b7136c2024df3855637c608c830e9bcf01bc034801f001a379a6eec0a9014e01bc03685930b5e37726f7c5ab09e232126f6cbe305662d3a6f5c3ef0ad92f765a482b317b937a62bc84089bcf0cf41dc447388e635fa6f2c33109f9378e0de8cac8b2316446f0c6610855377e1b68c749bbb15042a185450ac9189e34686269ba301a40368dd09bb703a40ab4dd98b9e17fc0a14dd789de13fa6eac62b0cc5374e01480569ba3153412c46ad8d5a1ae26e7c6b91b9b1a3427e4dcb838236822b1c5630a7d15c635c85d90ae133f6037806b19f92b266b086c890533604215481d8d12175c2c284fe827704ec56445f7807a023a1e5c829065a20721b9c1b70372167a189c59f03720b5a110c3cb06260d1c2fb837281b303641104dc981f20aaa6e3c16d016d37162538dc3874e174a6e0c3e3069d29ce6e08a73040e2f426e0c203041e296a6dfc32f195936f620f84570642167a6ddc41d1ac536e627785009b6f010c6904db59b6602dc03582d68e970cac197874a9b6701b413880b68bc7151c29e4221808e178a0d3c239034e08826d8c4f50b6e167a041c54f010609626d7c56b050936b60b880e3021536ae1f0834e9b1f0f6c6c74da985d20a4c1684da788fe17126d2c65f0d1a36826d1c2b11665368627684fe9b3f103c233842c9a1f1a4c34345cd8b9a172c2768d0e9b3b11fc25484e281eb03d41544d9b8b2e0aa26ccc4a50871365e13882f49b2b105c21c4d9388f235ea6c8c5450ba5363e18e834a9b1b10e46c5c5950b81362631d869c9ad3010419d433f9ad20e6a19bc33700260cfa6c3c3f31b0b1ae42ec85729b07033c0474d818cc21b2a6bfc5b10b8135f632783989af7127c20b843a9af30a3416b4d778cb61a2427e858b085535d632d842a9ab701840328d5a8a671b0c34c85329ae71ae434f85349ae31a6430a4d6f84520b5a6b6c4a106fa12526b5c4a31ac535a634c864a9acf19f42684d65865210e26b1c12f092d358632e842c9abf17fc2e74d5d8d321b0a6adc27d048d356607681429aaf194c6aac61d0491354e114853c9aa308a41684d4f851a0b426a6c1ab0461352603380611a91352e03380651a8935261f883989a8f018c03082dd030205026a2c4ef0a691ade20884888bf7193c2fd45e58942126a0c1c6970d6d01d60c185e500e9350e01e808c9a6303546984ae9818602e40608ae89a8313cc29d4d3f9a7e306c1b08c129a7f0d541ad8c1695fb2bf42838af29a7b00c40464d138a9e0efa247c48f01cd181617e815b0c0912e620e849d09721252628c4fb1a250f1e62883c7079e3132628cc65078a314269dc321063e167a133c20704cd34e61f1834a970b0a2c1534b7f970a141c5bf4d37809e05dc05b4d358a8e1502699c0b5080934c626d819e9a5f12ac2e94d2d85ea34ae14982d69a530bb405b4ca382f6328a2b1c5650ac6)) (q (ReplayFast.packedGroup 6 0x39e29b854900c2019438187790eaa07146ab80e68c2b187432945378a920b7c387425186621c020cbc71b0b4a1b3438d861700c2019c71140e780ce018430b839907d20e6c1948e211a921e1c2a485d100c6019423d84e9088236640b7814f082e039c55f85371575050e71086170b4a019c030819702861ae43278e228287388430b819704a2121c2a485d100c6019c03086d302ea123c36e839b065238e430d85fd0dc61e5c0a1833101d210fc3b244879c421e82128ce21032e12cc30b85a500c6019c03086150a9238cc12886b90d86193c3378d490736121c3c3832906621dec3268d3d0ebd09462a4806300c201942e4877b025e278412889da8c2b38843d087411c42065c25986170b4a018c03380610c2a356c71a873b0d721b0c327866f1a920e6c243878706520cc4381870108f634f239dc5c90da604bc38146159c42065c25985a500c6019c30a861d0cde173c24386d3025e1dfa369c06300ce01944f1853713c1065e16c8e430a921cea0a0c71b032e35f430b806700c2388c0a085491c421b4c36ec6530bf7187471c41419c421b4c30b86dd0e7605043c38d490bf6351a0a0c6170ba2018c03380610c9a138427183e902fa0e642fd81408c9b388430b847b0c9a1d7a6bece210ba238f430b85a500ce018471b85491c82390c35c8e3f1af9390e16c82df0df939062e4877e9c7f0fbc30b4e379c4238dc3c386170b4a1744031806700c21dec39d85c905b21ae4365864f0cea0e6435b83e90ebe38ee23d84e09c6f388430b8d490ca6193c30e8e370a9238ea71bc5a50ef61cec2e482d90d711cde0e28736832f1c6c71081971c6e1e1a71ec12f092e12642ce82d70a6e1e8271bce210c2e3524329861d1c6e38ee38782df1c730184032870f0daa1e5a71bc5490f411b4e17082df0dba152436947718b4a019c030809113be1ae43b6c2e105be1b4a0cbc71b0ba2065c0ce84e28dab071412441979c42185c23d81970daa1db2326c06700c20fbc19583990c9a197466084750ee11db6033806107de0cac1cc864d0cba330423a876c9c6b38cc38346d588ca185c2d2806700c20cc41cd864d0c9e18ec32e84310856161c21482a10d71065e30b85d100c6019c03080650ebe1524380875b05be0714124861b0bfa19441cc83e909ca05f40cb81410da938ce2a4878e8f0f185c033806100ca1e1c2a487050f0638c616f8e2f838a092430d8e2d8ca238ae196839a9c43388430b806700c21a843288e2387de0e62710cd4b0f2d387e2d28d5c9ae335f435c4c819902091a30bc6170f2d1d3e6a581c505be355435146ff849235c46a5469f85260ad230bc6170d3e15242a386fe8d3f185c2d2874f0a9e1a7c3844d8d8ba236323a7c5a50e9e1a7e2e38d4b09de1a7434f863b0d720a6c27f46178b4a018403281c505be092430b861d0c7613fc2c285ce9c3b11e42e04de98a4e334269ec4171b313396010800f03ad06a60d481f48c0b167415c402b80561812665c28d05a52dc6301812882770cc46dc4137826e04ec5b84729894a10ea379c3590ead1ace3798aa10d662a9a379c7290de531b6196895a98c7032c69e4bf5835607525dec417092d2e7e2cf8319173b13dc013440b8362102a073c14701cd2b5605f80569583151c27c837b0a752aae0bb82f48ac306a40fc455f8abe02d42b04a3b8452095a51bc03d01151e6616c828919091ce6027873906aa0d645a7479186a22a7a3c2c41108551e0632d87678cfa135a0edc4111ae9068e0d181da8ec3339426b475d89ba174a03ac13d017601d23acc06100ce2b5209bc13d026e2b02081c165089a040a3abcc3d06be3162219c0190016128421983388e9712841de4743946e28ec1a88a388e7b014c0268a9515120d445504739809e0134510873586a22892399c18109ad1cc661e836118bd1cbe1aa835b18911ca61ad835918d11c9e54a835315111c961a98a6a8e4715342e941e58c1607920edc1fd03b50e4e54c8393141d1c7e3a58743065a1d6237acb9d06b22e7a379cc5906c6317a28fc5990b26117a28dc51f0b26146a374c37d0a7503660af80d88dcf0714281466b8a9615141c242c98eba1b9c232866b0592149c29486f30dd211f423b86f507e61d5c3b3878115561e1237ac01900160cf40298051009e1d843c887990ee60cbc1a28b4d05662f82374cbbd0e450b26373847d0dd21b9c164847708fa1d74335805300a2013400c800b0de61c8c38f872107e61ca429187270e4a0cf41a2832f17ea29fa379c6e70eba16ec377c051009e1bb614982b885931b9c23e875d05921b9c335805300a2006400586e9057e1ccc39783f308ee1cf439885230e720cf439a834503be3872374c75d0dce119433586ed0dd211dc37a86ef0dd61bcc555c32f081e332c66e42c98dce11f4164475d8cd616fc3ae8aaa85930b243738c5782360c3a5f7c4ed09f928562078cdc85930b24335801900160cf450a42c985ee19ac5f782c90cd6014c028835906be2da45f042c98056030c029804f0032002c10380570bc218cc16482b3067a0d641af8b4c97eb081c5f04bef8dce11dc5f780af0156013400c800b09920cf45434bef8cd602bc0558053009a0d442648a92942b014c50a835906be2c6250ac053009a285c1a88a14979f1dcc29485230edd1bd629385230de92ef61f9872896d3) (q (ReplayFast.packedGroup 6 0x12540a4841701fe0bf455880d105421cea04bc06700c22be42a68063157e019456e85d1012e2bcc02f802500460c7c1188495016204ca02fc06100ce2be404b8af30a9a019456e871b00be2b3c0e981ab029608c4139858080bf014c2a6814900be16040a5c5250695025e030806500ce2b742a6840b0e36025c56781ab03b200d41ac8a0c812f0d043ac854d00ce01840a48359141a013402f8afd0f3a149428d405f8a9a018c0308067157e019456e805f04e60b3c05b816905f900ae38d80e70c2e0e340a585510e36039c0a580010c2e0e342e8806100ca00ac05184db037100ae38d80e70286052c0008617071a174403080650056061410c83d307be0f6c56f8adb04a22b2c04b8359140d0946030806515be018c55d8ae3053e2abc0a38ac509ca133c38281c50f050866000806500c2174438d8617071a050c073814b005606140dcc385062e0c7456c8adb0372345457241b980c201941a88ade830b018c030840b00f202d41ef83db046200940dc8389025e125c55c8ac3157a16543264079870e0e141918d6280571c6c073814b0eda1c6c07381410b8e185c2d2806700c200ac03c83e91ae101e638d800100c2019430b838d15be01e4009838507b62b6c1ac8a07006a00cc565829f155d01e6000806100ca2b7c38d80e70296018c55d8617071a174403c80b307be0f6c56d8359140e025c565829f155e037408e813301fe124c1bf833b0871025e0e982150b0101e6030806515be0e1418b831d15b20d4456d402b8e36039c0a581410c2e0e342e8806700c20194205809500560fa42bb8d1507a60e641c2864b063a01e204ac011002601fe11880b5070900ae38d80e70296050403f809504e600aa04ac617071a08c4012838507be00ae2e3806700ca16042f6879d1c3e00aa03fc07f0e36039c0a580010282185c1c680610462076405a8273070a160418e8097012a05262ba8708812f171c2d2806700ca1b3203fc71b01ce052c20580010c2e0e34030802503560e141ed807f012b2b445668359140901fe38d8575042e1c2203cc51b0d321e74015c4f10a69000638d80e70286050430b838d00fe121c2a88001019e174406684e5019602840a084870c2e0e34033806100ca00ac03c8095181630245c884cf0e0a1d3c3c14095814205042058231004a06ac29b81fc8057019c0328df5012600441188c0114c60d7c60440018282121c30b838d0aa2185c1c6808f007202442fb85d100c6019c00082df0e0e18546a587030d4219d424486b7081a10fc3804001871a023c01d8031012204d42e385a5012a000404b806300ce0184032802b18162dec5d68a63029215d45c880570bc2181c0c284cf1ae100ae1c6808f007200ec01880110122102c118827104e600ac2ba870904a2345410c4251871a02440478031007600e401585f70b02094421f859d0bf60b4a015c13500c6019c5b98bb114862c2c5d48bb7029208140158b8884a3019c03080650aea1c24292879d09e2094419f85348c2b04bc24c407f8e36039c0a181410c2e0e3436e80a3070e0e14009807f09b61c6c30b838d0da6024a03fc5a50a9a01fc36f82e10c291b7630b838d02960244047801100260e241c280b504621b4e2e88653825e186e24b859d05ad0946128832b0eb509460e282508aeb070c0df87068297121c0a0c61700ce0184032814105be052a26dc0a1014608c401283848287039c38d861700ce01840328537028605040a5ce2f0f1d050e38d80e70a6e169403080650b8e194c26d814b037a173c6aa8142829701940338bad00c22b742d286170c2a0e340a58093007215d20a5c06700ca018c5bd806115ba052c2bac29f1625136e329871b01ce186c2d285370c2a102c26d80a10462004401281ab03fb028c031806700c21b4c3ac8abf159e2b9c16781fd05fa1c2406882190a4a15d43ce834b15f91b4e0518617071a018c03380cb012617ec5ba8b730dba1c2410c85250aea1e741a58b7e8bf7052c16786d289b71c6c2d2861701ce14dc30a840b0ca6186c1c6806700c21b9426d81d30bf62bea26dc06100ce2b3c0318abf02ea1d6402f8ae703fa1c242fd8219009a1bc42c083d71b66136c17e46f187ca0c3613980b685fb019c0308aed15ce2b1c18682fd0e6e1bf22fdc06700ca14943ce84f10a6a17ec35146e58816185c1c6806300ce02440478011006200ec01c823104e21b4c5ba8b730dba1cec38446d3826a019c030806502921b4c36e873b0de21b9438486fe8e77171c2d2806700ca0864366c5250d9a1e72384c6f1038a1b9236ec6dd148608145d846dd83fa080453646d397522f5c5878bcb171e294c105802a8ca71c6c07385a50c2e14dc30a838d00c6018403283dd070a0e1c0128013062e0c9418e84910ca62aec5bb8b791b060d445be46cd89e235ca329c06300c2102c11880a104e209cc04782d315862af455c85970c9b141c290879c8c37169430b85370c2a0e342a846158b8e15343c98d5d1a9514de16f81410287185c0338061090e050c38344878c2e019c030854d032f1e4c0a1cd4b1c5a1a820a0c79f0a9a1c22073c71b090e050438d861700ce018403285490a6e065c2e481430e061de407381c50662092430a839a82871c6c0a08537032e1b4c2a481430c2e0e34033806100ca124409789e913be024406682cf0619) (ReplayFast.packedGroup 6 0x1fae2d187e112b11f8e170886900f221e239dc61b00e61cea3f0c1c511e90dfe150837e8d9f13bc2e38dce86ff23244518079036f0b8c428407f85c60b744204079866213bc2e385a31b9d00ae03f80950056102c0378079025e055405a80b306fe32bc24b8157198e06dc2ca810d03221b3a3d4c2d905be216a3c0c87f121e071414482a28ef316dc34f4627909e0b8c31344db8542136c30b8385004a08c4139857f080a12742e946278b46189a03fc021004601fa313c84f118e227c19880730d9619441cd408d807602322c7c627054514962c782a28543094c71282a10c2e095c12c83850076009404680a1019e15fc2c185250acd163e2c7842e8e7704ac17e4709819e0232350c661086118a66fe839a8c2f0f4c38443db884604c424b42a1843e094c712836b136e0a841ed85d3093a334c4b885290c2e25144b5821912f1185e2d2833f1a8a0b8434e87e30f5218ec0e18da08bdb18ec70543db85420f6c4db821f04a638941b585d3093a12343c08cd30bda25c429486170c521fac3f9821987da0862314c3310b4a0b8407687790e6e162439d82a28c2f238415e88208bdb169419f8d4505c21a74350863b0ca217b43ef42a187b626dc1298e25054225cc4ab87ef01da281448285d319a6127430889b90fc218a43308d9f0c2e1db44ca47e185121fbc17082a3037a0af412d883718c614a410d4617865610c2150c9b70b4a087c129831d1c4a0dac15087e105c2185a150c9b7043e094c712895905420b843f842a18b8e16941b586cb054219442a9857f07d20cac1cb4a0585d20c224dbc8c91162094c4db88ce93d30f4c1c249b7843e0dac6a2869d0d4218ec32888a30bdb0cc42f649718b0615f41e9863e8ef31b2c328839b00e2378c12d47378c5218ac33085cf0b0e10ba2f6c13b073606f4038825a87b70f6c20e8253063a1cda1edc3db043e094c18e8e2506d61de42f689710aea26024b8c5a512e6185e36e89710c2e0a8427585531327148c28b477987b638942fd83db0b4a087c1298e2506d6174c24e877908ca16f44c9857508cf119c236898c88cf119c4e1499393261b744ca84671371264e4db846713251de610f87790aea1fdc2ba85a501da257419884310cbe198434686cb13c7161427e47799396087c3f885c70b4a03b43bc49e19b0210c24efc40f15911cde2d8847708b11c061988a588aef1efc3e283310e010f6e712836b043e15dc39b88ce863b0c741ed838493b730d461783511855258e2e385d692c304cc696453585260bcc16842538a6a095c12c83ab04a524a61688173026523d62e384ef1955149629281d6915b12ac1cf83d30872106420b838a912f0f4c20447dd8b5e14823edc3d309c11f6625a8ce68cf302cc17a45f780de10e421d83170cf114de2fb85368fab1a7431d8e0c820f041c22d47c98026075a29acc8b0a691e8616088388f3f107c0134797886210ac14f8428831f063c0aa47938b6211623c7c6610d1d1e1e63a8ccf1b3d1e0e06a84088ef3185c3bc86c88f030ba470b477b88ca11623bcc58b1ac11dc62768dce8edb11946bf453599b214d23adc2e10fe91d66354856c8dbb13c430b45358ba6129c10f836b0eb21d6c2d285350fca0b8436e45358b4a171c29a87f1135a0b8407684110d9219744de875f88da10b23adc8c90a6a22c23acc5d30756233c12d81bd0fee0b843ac47378b461cda28bc5af0a2d1d664d98981139617246df475585c20b643ed474f85820aec408473b907a070c4e547379192193419f473188da11a4459472f88221adc667842a8e0313bc38084fc8e1f010c19e453589de14d434e870b8c76383a2bbc5ed0aed1c261ef857e8e0f2dc40934705851237ba381c2d9196a0c12380cd890a691bfe2aa897c8dfb0d1428446f381da367a372c32f19811b7e23380ed03021e046cf46dd867e25da368c5a501da2b22367c2b905e91b363e482dd112d19363e582dd1131192e49482bb11e9185e2e38d728c2b362427f45fb85c20b643ee45f785c20b643ec427f84fe36122f6c5ed05c20b643ea45ed8f820b744464577915222b42bac5a1067d14de3e382dd112914ce0c0813e8a3711ac4b0448f88d6258a243c0dd01fd0d060b4819e867f171c2778d7285fb168c17080ed1bb10a862e3853284a3171c4674219865a37fa0fec0c91b5d001e130800683730fa437941978a9228ea0cac72f0e6106162538de6829712847004149832636720a1c4a30c2905060bd86d081cf128c6dd409782de34c203bc0b900ed00c601886ce812305d4247405f8a9a15142a5802b00be028c048808f0da6004c1c4405f8a9a15142a5802b070e0e143698013012500ae26d8095011d0006000854501ce1e4c38d861700c2019c03285491c621c2a000c0e70e360504000806100ce065c30b400180020184033802b00ca2b7438d854d00be02d411881ab0285017e000802b02920184033871b01ce05042e880970296017c68a8afa82970184032806715ba15342058063157e0284118801103560b3c56782fd032a390c0fe41498a9a0184033871b004a004c0ec8143959e1e5c0e2870e812f0004015806100ce15340a1871b0c2e0e340a4809707d20e64327877082930184000806500ce00ac56e854d0816018c55f871b01ce050c0a085d10142027c1188011004206ac1678133159e)))) (q (q (ReplayFast.packedGroup 6 0x21fa179c4af1386017c4c08737025e039c2468375092e1674169823104e2005c0408e091b6a054c17682f301d2192c6cf8663139618ac3c0473780be270c4c085778aee0cbc4e5469f838a0b7c6564577936615d6236838b8b920e2a1c4c389094600ac24643a7852616cc2bb438787e61b9c192c6ab18f104ee0138295173d017e09d849f00be0c941c385510ba50e1e24f8dc2864b04ec24f8417064904ee02f836b19760e1c1c483230aa2270c39d83a7027626ca1d3c2e105be174c25687b8870f0e1c1d38d2e8277169409d4387895608fc192c47d087108fe2ca8cee8433099467d413b8b921b2c33a8c751341017e02f82530e6e04ec11f88ce82771a7c09d8253070e0f7c1e982a082771694129869f07120c94191838707be32ec11f805f06d6270c39d89930aea172410c8c750cea1b2c16f88770276219a10cc94d132a08644cd453585b20b7c431452581ee110211fc05f0a4a129423c84e107a622b411f8385082e0c5c6cc452580be094c65d8629070e0e241ef8323064a264c39d853707a60f7c1b587870b4214941bf82a10a691e1e4cc8525137a11ac2d285c7135a26644e48909137a12d420984f1051219b23bdc2df10bd094e02f877b08fa094a3bdc05f093e1b723bcc901057624d239dc46f0f251cde252823f1c751636662858d054515de2bb82d08e1716dc27b859e8e0b0bd466341ef8b3216540f741b7852606dc06e82d68a43212416d889084630b5c1698271046107be0f785208dbb152c2e946a585ca0b5234fc05f0c53152c69746278b360b422f6c5ed0d91094e24f841704a518961968db884a710e46bd8247862e35a204ac49f0ba5017e04a898100be025430d824680bf017c2a5825280bf025402f88b1070e0f7c1e982a10c3716944bb837f10d914de14985b30b3d0a862a6857e848f0254458418f865e0a820accde10d1d01fe03f87af05b61ef209ac2d905c20b7c3d840c785be1b2a04ac05f018e15342a58387071202d4012823107a6174409a84e5016606740118193012904d6063805f0a960e1c1c4832507be32ec1b58993026a14da09dc21910f504d602f80c70a960e24192838707be32ec4c9854d06d614942e38389064a0e1c1ef8cbb132602cc05a85a306d604ec09a841102b20ad429a82df00f22394382895a82b3056416c818e8277168c43c89bd135a256416f8411191212d466b8998826b171c438813b12a5031e02f824700be031c09a8cbb06d61fdc645838707120f7c19289930a6d15d64d489a512a208644d745379396270c4ae8219139d0ffe236832f0855068e07482a2818f04d402f81a3018e322c3e585a307fd14d643a887d043221a2292c8c31192228c10c88cc847f0f4c11f43ff8fe20dfc3dd43db862e1c3a0c7c5c70b46063c365821f0cea1adc0958d2d05a90e66095821f05ad0e2e20884da85d30ba40f6877885430a8432f842a86ff0b7c3f042fd85be01e2128c2db0d9505662e388651272246409dc2df027504d60d1815900be04d42d188cf01da0b8415a89b313961e042e48624847f0ffc1c34135826a056429b805f0346233c076823e848f185c63e8386847f168c4d989cb10fe17240e286c9198a197419785248347017c12980c682b3068c0ac82e101da017c3148c7d0b8e168c65d836b135a26f430b84110f0e0e2c3648999064619742d8877b085906de14982d70a6a04ca0d1c05f018d063e2ba86dd1391056602f80c704a623240db818e818f185c1c340958266258416a405f80be260411f854d0a961a7c02f87e5012a0b842d2823f00be25dc3f0854d10d9025611f854d0a961a7c02f884504a2226c3e082e300e622a42d0854b11360dac35c864f1c5501e62e3813a80bf08fc2a5854d06d61a7c02f87f70a9615344e5807910fe257417080ed06fd01e6128862680bf0dac2e386a500f20b7c385813b047e15342a5869f0fe21c2c3528079047e15342a5869f00be00042e8807301da0b7c2e385a307b60dac35c86cb05fa186432785fd02560e640a284970c3605640638323043e102c04a83850dba091c12480ff0782068c556470b8d4a01e411f854b05be1faa350c6a10d1d1b4e0e187fe80f308fc2a6854b0d3e1a942a686d30e1601e43dd42b5852636a417485b308160ad203cc2e100f11c2e2a5854d10d11b4e2a688788d4b08fc2a6854b0d3e1a941b588c90e161f2c2e386d28e17152c45146d385c604ea352c23f0a9a214234fc5d100561b4a329c2890b561a9211fccd9047d19462db82b88927124c2cf44db8b4620a20c7c5c709b50206040818e8c53171c17084da8b1316cc3f7457788161a7a26dc5a307371c2c364437f80e61622150c68d1c1908fe26d848d047e1f9411f8981047e0a8445885a505c221b43f08976847f136c246837f0fee0a8426d848d06fe08fc3dd82df0b8e0dac3ef813b0fe108fe3d7836b04a21f1c3df87c502761efc3e2833109de15dc27e823f0c5104ee19885a30d961b2419f86510c760e6c11e813a891b128c329437f85420dfc24680ed05c20dac43f895d00e6272c2c4c5a3038a0cc439b839b0546193c2c486b8891b168c1b58251113e213c17180730d961944195839a86ff0dfc26d82a101da0b842e385a30b9e18ac3f1873b091a1fac16b8079050e165c15181bf10721fbe29485be8e771f8c2e382e10e76) (ReplayFast.packedGroup 6 0x1a34179815305ca1ac2179c8a312ba21a40e28db902a60cbc4a4424b80be039c03c8ce10492090449f88990f0e054c1c589228483090412585a10aee0a1c361866f05e621fc6ef886e85e716842bb86b90d1a1b0c33785cf0c3a0bcc46789d31342071436382bb0256243c149858905ae20f410f827904890bce1b68c7511720b960e28624850f0b643df424b848210942d085770d721a34361866f1146253c4ae8869038a1b1c15d8db90256239419482930b6614941b941538b4212b420a83290d9d01e6073805f0aee3384143824902a616842bb807910d221fc428836d0f0e1abc1948331049621b203cc5a10aee09f416d807912ba0fc46c240798b420b6c1bf85a10aee228c1b686af00f20ca412588b082a71684172886910fe21bc0a9885085cb168413e82db0b9e1b0c30e866f05ca0bcc46789a1038a1b1c64182bb0256087c695890e85e7168416d86c30cde0db463a86af00f20ca4292896485cb228c4a781c50d8e1a2c15d812b043e34ac472424980be33841248870850f09042d0857712322194497893f11320db43c386af05fa0ca4491824b895a1052120c5a1123224b4497893f1132054e20984b50f0e3222073c4af0dba054c4e6815301ce017c2bb8ce1127211dc2d889cb10f223242d282410aaa272416085c30a4e20e2120c2db0d59054e25786dd01ce017c0a985a10aee22044a089d305b61ae43468ce111a207146dc8329082a08de197898282af13bc2b782370482185406641538b42039c02f857702a63384238815710fe214443687870735055e238847719c216842d884af0aee0b6c13e82490b9e1b0c35c861d0c5619bc34682e505e60714345824b0576368410f807102ae04ac40186b70966068c4e7890f0526042467685c30a26116a0d1c36b04fa0b6c2d085cf0c3a092c038868b0d721a346dc852f06521d642b8415785ae055c14381a285e7383c46742e59162186c4c04249849222f20a9c5a110ca24fc670837f1131039e073812b00be15dc0a9893910f226644d682db0d8e19d436585a519c223220a9cce10b42039c095805f0aee054c172886f10e221443638787190d0b9667082db0b4215dc361866f05ca22f436388b885cb168412486c706fe2682124c5a106fe26ca0a9c1530f0e22620a9c92f125a321c36340e781ce017c67084af0dba15dc49c88c9139a21e42d2827d0576242414985b3074e0dcc17280f705e61c0a079c5a10d9d039e2d08ce1095e1b7402f857701ce1e1c0a982e5074e0b4c16a80f3050e087c12481c50919094607b847d087509262d0857710ae21bc43884130b5a1e64277887e82a712bc36e8251052616cc16b8cbf06e6087c20580f70a4a0ae40ab81530652044c038821704921ffc160886484a31e1c2bb80f305761684488885704fa071435c87030c3205f4125807102a903ce2d0857711b224bc496893f051216b420984ef1909039e2bb87bf119e234444c8851117209f412885d70cc218dc073815702a601c40be889b0d4a0c12073c0e901ee367c45840cd89de14c2047c2d905be218202fc12f0946017c01585b119fa039c20e84c1097e126c189831d070a0a4c0098705019a0284047847702aa043422f402b894604bc44f85950b3a08c416b80110816033401587f709922124051808f057204340aa405f894604bc02f85b119fa039c20e84b30bca0b241bc831301e61eba189c3130461017e251812f112a16542ce82d70816017c3fb88491b160ae408a811102a5017e09788950b3a08c420b84a319c2020416982d7043e005c206849906ea38240a9815501d201c402f875f115a11b44bb475f894604bc24c80e906d6351434e865d0ebe3514351861d11621ea436a886c915b171c46485a512ee10b433087870d95017e02f88ce8057128c097802b0931227e251812f1ad6126c3fb83dc84930b7c0e286e70492187434840f381e602140ab489b85b609f46404895825e17946b583750fee1322431c6ab0ae521661f98d668eb30fa41dc457587e6381c3ac4535857623721c5c38b112a0cbc29a85748717218c414885908da0cbc16f838a8f8b0aec473442585b21f121b9c23105ae0084012842506e521de3c78502872f0fbc1cb48678576205a431c8291115217e05184c884a3171c12846838d0613422b8c27d05b615c2356c27d0d5920861468cbf19651ac6458846d10411a0e34186b0909f0aec47e484985ae365c169484384fa15ba353c6930d4d21062aa89be906f0cac6604821882220841b688ce905310441b6846d10430cac1f6842b072e193c32f480388221212066c15302ae033404745778b8e15da3fdc29505a11fde052873684a7094c1eec3dd09911fce3d782d08fd7005c0dd822b016d1f8e20083bc8fc3013c02681248fbf01ac00e82308f8f0134028821a8f8b210c16d888a8f8322f425a88b88f7f226416d88508f7b200c16d87fa8f730b4c16a806d0f5d1ec6035806d05a91ebe14a8297004d1e4e1f98c788ef70b643bd4525895a14923c3c2d905be21923c0c0471a0d11be15d88fa882b105423784388e770f8c1a44737816205ec66346a5843e1a92292c47d0a49192e29385be8aef17244d9448d8b4a1b2435c8cc50c320a8c12480711bb50e262938ca085e705f40a9405f80be270c4c082f307120c8c6b5848d0aed0bce179848d85be)) (q (ReplayFast.packedGroup 6 0x90a105c4a10929011e02280470096288a016c02d04161aba370c49d095204ca36ec5d104b11b5602084388da729642078ccc8927124c16b46cf87aa0d3a363c6c703fe08245e846c7976a080c5d546bf8a521712356c4e101aa138a09ccab3160e04e4584402d805a1ab2358cb3f143a0d6c59e4281890204ca11cc23904be0a02357c00505011ab610580568d57027c059840681cb039408546a5894a11ec27446a3801e1a8a30fc2650c3e07f2351c023067519d615986748d3b0afc15e889084df06c413781f087a30f441e484d08d37153412b45e586fa179234cc4bb0fb61252331c4c1004e03bc15445598ada1aac27e418383061422183c6170ab214ea178c18b05e20c1a312c3810929038e02787b901c6009a1cdc39b0c4a0af416088d88c4b226415f888889a705a403580d50d7d099e159826688bf0fc426a4151893e2ef20a2c65b0c8104862798532802b1dd400a81210236189438c86ef0e560aec187873e8243013c0268121002a18943c48051059211f43b18719028a1cfc15d86ed0e5505160be8053009e01340c886e105c203b46cf86630bfe04fc0a281511426113450b415180a6014402780b9005205445818b01068a081c3cd8de90ded05460298051089a2c3410382b30d350056027804d024a00543128cee802b1dd438c80e9015e02ac26486250f120144027804d002a002c22f876301fe367c32d867d024e05f40c8814702a21cfc269846f092e0aec2ce82b90e551a2e014869a8c4b189439f85b30e320aec395468586d614ea227c40f089d19d61588bd48c4b19d42d882c90c4a16ec23780530d0a174c38b8b690e7a1d5c0dc835518891a16029843309421e3439e871f03723112312c5b30156013c02680150016189438346758b621e240298051009e16cc2d7872b0f361dd41a2846b08fa2fb41598b5a8c9b0ac41578b348c6f03b42184625824a064407f461b80a2013c30cc59b0b260ae230acd0f0a1517ee159844d17c1175e29982290c4d14ce2a48d52894717ec32643c785ba14ca0fec26503f9001e1598006874712cc1e3433f81120e8a128c4a3067d04d6256825080ff04d403f414b8a8e052a2eac49f1b290eee2d98c7a87730eec2e883b88b9f168440e433980820ce2148c10b05220aa22dcc47b0e510c1616d827d060916060e68cb28aef0604269457180d201bc1df4531832a2a9a20ec41d181e0c0c5cc452587a61012096c027025a1ee2066c293019914860a3816d999605b4424451d851636c2289c0f71b250f3603783cc848705ec169423d84862ff4575823d1765090e289823504862b82289cad304722eba27bc3d70991131e2638498879b0c5c01343c7879a0f1a143c09f050d13d613b856687c30f841a540d9889a0362277ca6f182a0d5460c448d8b0612342be44c1851e0a4401344bf82f2049a246c3d9080912262b3858088df1e243be84b50ee9117e236876288b711b423588a4884b0fbc637441d85f20bec5ca441592da11a44c7440b87da257a06fc0df01c2167a1d3c16f09910e8e2578d128737201c3a7881a87330aec406438b8a92174a1c2c2eb1a510dfe3e288a486eb0e8c2e94373969e28841ac8b4c86db07a470c433f825e126a18ec0a1013e0bd2189c5970b810bf618a834c85e7104420789868347068c15342e58aaa1bf215ac92311620aec47742878146132a03cc55500f1094e256843a848306ac671423b89ea2e720f5c4f703d61472118c70b004d07be01281d4834707240e7802683130dac24141578f0e1efa066c5b919d902063c7878480f3168403c85d70d8623d435486990ade08d4066407982ae1aa434485d51bae08ec06640718faa033202fc1c5048100ae02f89bd00be270c66b805f005601c415a8ce10b8e13bc2d089a710ea230c04082df0d9101c6015805f19c2068c03880790526171c2d089a71322255420986c306da19bc0f7407980be33840c4893480e3017c670802b095e01c414986dd034624d44d385a10b8e1b0c3378875132201e420981ef89120e6419f41a38ef614820c4c9010576230a038c93510ea13bc2e385a105b601c436480819202264417288c280f3171c46189c5038a068a038c46f117500ae66b84a3025e13bc2e385a100be00ac15a88210ba601e444f8551081a16642ce8cc30fbe0b4c16b823105da0bac10f840b002e02dc1ba814307ca0f843ee8155019a24044c888c3050e1a72015c253094604bc02f889f005616642ce86dd0fbe0b4c16b8231197e087c2058271010201c438287eb06ea050c1f283e103de05540668875137e1a740e2863b1b41055642089c480e304bc44f859d05ae087c3ef84a304a6017c3bd81890e6e055424c807106d63514351861d0daa21d2129c05f19c2230a03cc12f113e167416982ed0946174c12980e7028601e426442e588260a1e14485ad0d09017e681805e849711b442c42498c8a1a3a120c6d310a1039e25786dc80f306440518e0280bf335c02f80e700f209044d68ce112b2272c4cc88c9082612d42d28c88848301e40478ce102a7224c16d884a80f309242d0805f0aee039c03c8ce10482092c14386b90d1a0bcc0a988cf10fe0cb4373415381ce01e4670824900be09042d0824b050e15dc35c868d05e60b940a9882910d90b9612480e700f2338402f82410b42092c14385770d72) (q (ReplayFast.packedGroup 6 0x11f4029872100160064027804d0b7e1654237878d0cd61284219813e809b1d44028804d16d214a43b586eb065e29d2027c56914522f3c3e3876e80331e24057809d0ee610241f98e1b05662da4027401786aa2f8a005ccd70e72014c23e875114521c8437b8789015e027402880190016005c6f48cd103aa0cf43b585230fee013c197877305660fcc5f140538dee1ce423e8cd7059228a4237872b0f1a1d8c02980510032002c19e8795009e0cbc2fd47398dee1e240de85dd0fc2336c07487390ec61e6c3ca8da51b3d1ce666b877485cb13c4172470d861e35dc0be87668cd702bc00c84950cd6174a027c053009e013439c83730e1a2d6238cc35517451c361af8a228c7b0cbc276863c8def11fc055804f009a18760ce81268c3726a45a442458cbe13b46e640ad8b46277a055c61b0e7e26cc39580ab0a522782055c72b015a02ac17a89b30e7e1e8c3ca82bf0dee149c3cd82bb0e320afc37b8051009a085c0de81cd1b421c3434882db04fa1874122821f1a9d278615f86f6936702b405582f50b7e16bc2d8879b1366278439549b380a626cc61983450e41186e028804f0c0a186c29b4a1399ae0052503c203147d278e2ee852a93c3014402789c185620abc59b49b7894a13824d9c051009e07060e08bde8ceb19d45a282af166125c64d48b468f8308bc16b45fd8b421dc20dcc7c1037217f454a47c1954231141aa8c5884cb0b84132420189da08023dfc7bf0809187e3e088c287930f2430f495792e20c3a31bcc4918be0d4463442658c6e03b44ab425f84be099460349af80c2019c55f478180c61e02032c06500c2019c56e443f883610fa224c44b0892307206cc06301b126a64d4844d089230ba4d4cc31089630da15bc28b056d269e17d83031671108e2118421004d1476191851c934b0f141e483c318a505be274816f09c115762ae894c84031a3432186970a020d9c100850a933716cc67749958766350a1efc82107be14ca113c54909f6089c29e42238452088a0aac15513811bc603686f088bb13b40e1850087c30f8422e41c185662d2a02fc05f100e07040e18850878f357c1e34993888e11245a2498f877a28dc1db498788d233040a2836492e713b4705466d88d6104c25a866c92e30344691496d86c20d4c50b451f8046004c07f43e187c2147a2aec55d1a810c6e021831a817302e46e949579baa0a8a07dc0f101f6009a473c8e712ad069e13081a6847302f411c4699893a1a62183c545060d25862a78cd8848309341204871828e21c23f5c2950fd516462d1859080f3171c03c405f8532017a4afc2e11ab10c3629d854107c60c323efc1d303ae06ac36e47b9894e13a201ec03d062e0ea419d448b87a61f7a0a6c17501ba053424546058b2a18121a3c3470f720d6c1ab835315050d1e1a3895f06c20d74547495f98720d8c53f4347868e30ea268c4a51c75120e13a81f686d7134424183e906d604024aec24918e5255e646802a92a316b41a284ed03be142a356c6430d0118f62f486e48be7129423c8ce90be30394301843a8bdb168427685ec8bd31e3c27e45dd8b5e17022b6c4ed0a110d1e2b68c5483c31ab420384e082cb23d430882d0820b0fcc637410380c201142f94009817200a402b85dd0be218f4030804502ca0f3c081844d0bd2002408281e1068d25362a0853b04e615924a2c4ab0871241611781ba836b0adc15c8275036923ee10b88f584ea07e20b9c17305e90c4e18982a691cf151c64548e18412375a463c6c5170a03e432348bb98a23472456c46b096a33aa44ac5a313c1207e541839115010f2e44a83cb103d227e69d834887970cac1e5489b8082348244ac32f0795224e2938e28800b030456a830300091e7e4f186c88c7f0d7c55340e181c21e7a27ac63f09ea0b42118c28b0a3a08c2448c0dd02651c2601c870890e303740b4813290cb34ec1a643a5874a22ca374c5470dd1218e1d88d1490b3152c63e484b99be170407484650861156e2ad8d24908312d44d1456d8f720d7c548455989da15621eec5550ad909466b5825104860f72414c17b099120862a482290a8120761be8d349007151c2a7802a8fff09dc6e340858abe15941ef854080d301a4042812c8917122c09947f7880e1f6c64f47df873e101a3eec4a5066d06d60da81f28fb7101c253840881b30f3c06c47d58166027c20447c582ee042a311c6330c45088622682208f7f152c2be47b98f722a141ac8c408f730d441aa8a9c8f531154229859e8f0f1e1c0fb479989da142a3c3c5610439040625783b681af035c080477d808203fa3bdc03700b91d7e18b833c8c9b19345ee475985ae05cc1684757831a139a3a2c18d09c51b2e0de81968bfb0d641a88a88898f0044012833c827f1d141f6876b065a311209cc6cb0bfa04fa09bc1370271029605480a500de01ac263474f8a92349a39ec5b30b851cde2e2811d0e53366c2df471f823a0aa235ac2930d691c5e524852f14b91bf6036806b1af1179e6598cdf007e1bf203bc5e700ed0e961f988b6800b0014142439d873a37f428140cf874a033c1e984068e1708a46d445ef8bde13f2382c17b09c51c0e0cc830e8c3f032430f46fd845208bc0ea41f184ea33dc0f881b3054d1bbe522835b177d1bb60088cb6851f0a3c15346af841a083c431850282870df40a1424382ea) (ReplayFast.packedGroup 6 0x218c15042398e2e08e4060820f07570a14166c623059508e65e383551791074615988dc8397073c6e8830f039607442a683090332046c31382a90b3a166c16687230ea21b7412c83b107560a846e08326839f073c0fec96b13521cda00bc0171371073e6598267147607ec17b829904720b2c31985e10c6218846798467039a073c0de88410bba1c0c2af808b03fa02e44e9885f15fd0a4614881249477099c4f185c483df07bc19e4a2999ee0c22102cd3f040a284e5f2835517d9283e08c8cde92af08544ab428789ce12741434a0d82ee0c2a505cd3b195e227a504c5111a7508e611c83e693c32fc41ac8bf691232584448496b92ae25aa4efc20f041a081c5d249b993722952155c2ab18ae0c4a4dcca4f06a2294211cc2390b5e099c2e046dd866e327c1d986dc847308e4295405780ae081c00bc01706be0d645f04017802e2faa4daca09141e0d4450549b399d20a2c2d983348a5f299c554852f153526be534835114d51c5e38b8a5291f7086c47a8308908337a43678cf30f46099c20188410b8202a41e985950b2601444308326847333cc11c48bb94be2a2c2978a8080af0b2c31985e100ae02e40618af506aa2bba393c35f06aa2d62260c8fb061108e611c81fb05ee0a64165862f0c6218cc2f586210bc20f9c38187a31bd207ec4d482671176170418986fd0b2a165c2c981cd0abe0144154830f0612022c188818b197a1c9c1a38ca7069e0f0416b8891090213041b0836301722bba260c01509820dbc1ae8a80935308544b5c313023a0aaa45dc7030f4637a40fd82f704ce170418986fd0b2a164c0e6855f00a2022c18b872790821b3c1e98326862f07f457480b900ae00bc5784267861e046c66f42399bd20bf419b81fb05ee0a643d187030b020b2c045833d0c5a18c431983170c1218842f083e704ce119418982150abe0c2465e886104720d6c1b180b915e908e62608357141629ac11c8a6089832a8c54c852f14c90f9e2e285bf0b2e315c154426784ce08546f942678f460cf418b8703066e16040458de905fa07ec17b872709420eb426085c10626165c65282110abe0aa41f38309061e07f4086861301722adc56b826715c11c9e19b8727115f0ebc2e947278e0616043d1808b1bd20bf40fd82f70982157c0fe80b915fe0d6457b41fd953a29c40fe8aa8898316ec260468387e61a0a0cac1950e4d22b61eb84e2914315544cf47a58f4a271243bc6930cb121861d783ad0ba521063c1830e8f4b21044da46838d0615ca247c46519b6335c2e08ce90b2e0aa46f887a508cf119c247896a90bf0fcc4c6896b1372207e19788770dc91ffe2d186b90d1a0cbc27e858b09b51ff63508bee8fef0fbc1958345130d1fce018825a8ca7104c329402d846a00b23f5c49102ea34223f1c3ed11410f761f983dc8fc30d3418f843880a70a3402947898a961e223ecc063135d1e7e2d0879e8faf172445647b1803a1faa002c20f000900b6060802c8ca7169432940e38f62038a331c7b10cc50b962d482e48f8f310460b856b18951ef619788da8e8b1f6c3a244c1851a348444d81cf0555014626080508f6b1ef416f82d90ff9054e45b82d91255023e04781528f5f22bc16c892080a3189c0108050825f04bc424405380a6337a3d2c19d0bbe05de3838177024d1e8e0e78dc88f37268c20989b48f0f067409447518a9a1d4434d47738f0e086a368c6d10ee61f5a2b0c2e105be1e9210ec21d0436158413a830882e70a34659879b02e632fa3cdc28d1966353416842ed85da353a3cac75104ad1e362a78d2e8f1312ac3f1477581ba21223b9c2e310c1146611d8518836b166c0da476f8b8e273a272c4e5023613823b5c5c710791d9e25283e51c751d8e3d682dd10351d8640b82d910091d460468258880312d44df43fd88020ff405b419f814602cc0cf46d185b60b743da45f785c21b42220cd6d1395004e012801303a900ce09181270066324a20dc7f110f201cc4ac4419813e217a19ac11505710cce36a85f681f712ac19a843b08720ccc07d43358956106420d80fb066a1102390c2570e42096236ac6d5087515f62e8857c8e9734dc093473f8b8e272a39cc28b0d8a1184153472b866e0c9a390c03b03ad1c062d08dce8d7734ec35d43958ba2096a1c9c0fd0d890e3e0508c98802b00541c9838f072a283221fc4b509a9002e005843e8de3002c37844238016108a07dc00b01f50c36005830c8def002c45d40e18016038211dc00b047508c600582308ab7002c2ad4069801601a2375c00b1a0919ae00587fe8cc7002c3f944d38016134a313c00b0cc504b6005812c879b002c1e6438580160e12260c00b0981189600587ae8277002c09d45f7801617da309c00b1c1117ee0058db288c3002c23040b7801602da013c00b004d106e005841a8933060416e87d888df1d841818d848867083c527407d801617940988d6d06fa151416788bb0a7e328c200807d0e950b2611486271041069e14a822f05a1068e0d182cf0bc9068e2a3837d103a14fc2798d1e827f35b42cc84a106fa20741678498815f002c2118625004d02ae0058c50813b108424a405381de014600581a2809f37943c78700809b067c38340198c26069a00ac81f1411002e37b80ab061e284c005831302360aaa005c6f719ae005437b82c909661e2466b8a290e72))))) (q (q (q (ReplayFast.packedGroup 6 0x8c2c0828d0f46001c00a837902e602c409940738dfa337c01280e1051a0c6406c859f048613e44248173029a02842e9808b0a96326c0b04017802e01cc04e80af0b8902ee2e48968815f11fc00b409d851a1bf40298d3b063e008c003851108fe11cc367834f013a1a640994073802e0884039409d84861d5a039ccdb066e005c66f87a300e61bf40298023004a16041468007015e02ec02d804d0d56101c424813307a60f5c370809c809b18dc0268c4506ae30f2057c11d037213743ae86ab09b21544057813280e7336c19b801719661bf4029821508e611fc2e085950b260c9c1a386ab07a632e438340178dfa014c0128cdf051a005c3f786bf0a5216bc08e80728127172447e407382ca086a00bc5810f46024c65981bd0dfa014c011802519be336c146800704be059400b80730642363c69d85b1069e36ac05a80a3016605cc099830d0ba202ba039c403066e037c08e810f0b8616c403984030c6e11b4234804d129610541f78c4480e7100c19b8637009a2fa45aa82b300e501361ae835318b1005e003858119661bf4029828d042a005c69d85b10b7601261a78029814602cc02640178806336c19b834719b60cdc66f80e9196606f423285bb022200a400b884b0cbe1a3428186d1112a106c4ee401788060cdc0398049002d01ce429807311d900a6201833704ce005c014832f06560742133c403066e005c01482b311b60cb4475407391b623ac47487cf00e60fc41ce425f99b6337c37e8053051a149c2d78389066e100c69d811d0371096623f831284832e6c1818c1084730ecc12d422188fe1afa0e6c1cd1395087e2d086c90c7632b46d08c6c83fb34440b941ef986a29f41ac8c2e83bb16846554133826621220eaca7d06aa30ba0e7c37b1a6907362aa89c8839326c425a899e832b2fec1018c24830f30841018bf6808f151c0234161883e384c2cf83b909f215420a7c4c50d65001e66b800681b3036423140df866e06e206cc11108b101960328186817b010c0f740bb832a14c2048c5450b0502161af83591825015e02b808506c20d74550408595120d8c62240079a06001a038ca71183e0d6460d4057989218fc63440518c520cea003ccdb000d0126159802986e61c9c39a8a22800f07f4003401580de0dec028400994a20d4c5274007996600a40e480070a520022003c0290392001c004ce291bd223ea003c02919e608440e687a303f601c429682f7053221046f4830f13661c0c184818b0dfa022c0288023062213e43e282670b82075400a831b066e1d7c1c6854719b2253465288710782001c17582cb0c5e17ac1b8800906c631c2004cc6515322be45b180091899001e3118049000e28cc5488a1114e2289c55280bd04c20362003c35917062d6c62e8c1b02c2001a024cc1f153a2d9c62a8b8718ce098457480d8802b13e4188808b0a5a0bdc02b8347194e0d3c6d58dc10782150c16787d900ca012400a836306ba28b45458a8714d205841e44015859618bc31985eb0bc2021400a83711531021605c836115dd01960328a5506c22f8a032c36306ba293a02bc3471b820b2c31886330c42178418b402992d601c40148cf31b22151418781990316337c08d85c10b2637742ad853b039e15fa014ccb300520f9a023c0850a7900a614680710a5a0bdc14c852b0a0a13cc2d78cdf0bce17042cf803f01be226c6a782ed05ae36a40728091026633dc09f8cf30236087c24084930842024c20185430e76019400b8029002a26d43a180bb00ae011c1e540bb950e1e445494047808e05741d18057029e077415980bb099e28920a7c7bd11b9015e1b98a7f04422a02014c01700ae053c014802f05662ad210fc4f30a921d3c23083230a8108165238bc306b22f02020c041067901c6038872900e20c3c08d85c4839f0e84292407180e2255c6f94071839e14a403841d58d8a0a420e5c6cf1412323a0c3ca5717ca0d7c5f9414f840e32c416186330bc202e456c835f15bd02ee05d818680e30aac0a78071091e0c3c66f803f0236191c107883c829f01c424781cf0a46072c1204071839e148c102846519d217045148597055200fc187810d00e207540f78bf5029e00940d0834d08ca15a417b8299068e15e468a8239043e09641308203059618b431886090c42078c14282b3018202f4501425988ca34fc39288ba84730e844f4421f88ca1c5c11c835b04be34fa038c30908ca17042cb82a9061e04340cc818b0b261654674852319e615a417b8299046637442a6846104b202d430b83b107fa087c15085531b821bc4193832900e20bac14184650d62112415988f285d70bac52a835714a10bae1ad836317d508160e7826719d217045148597055200fc1208a0d03aa07bc5fa80250409083e1078203040e29c2107ca57041e2f32102c5c10b2e0aa40868523069a0c240a7856905ee0a641a385791a2a1b7465f82eb09a60534297866b040a030413083aa8dbb284c52b42cd859a0acc1578b46859b368c5ed42418b82165c1548ce91452148c679856905ee0a641198dd1061e15341848461031606640868259016a185c1d8824107fa0a846e086f10c4619ac141c26104060b34141466b94e22cfc60d8c2315d6081c004462394ae2fb41ac8bf287fb164c2ca83fd1a2e1caa1d8c79511220b5a12cc54d1ba2184c33582590f2a) (ReplayFast.packedGroup 6 0x7b46d0404599ae01f44cd8085002a0424449815704660112084c01511ce0b0a03eccd7010a0424449821702b203cc11685fd0b9218f44c2807d131908b64c5821f88d233043ff821b8cbe16146e64219881e16a42c8421799ae00540ac82170c7a264210bc8bf131621cc0e2881e82b316840a986c90cba1ae434684fd0b160ffa084c0851336224c0ac821712de0fcc07985a10436042423b897d0ab21dc44c0855301760864374421b87e625f44b28bef08d60924637421989f20f8210bc97b09da168427e868d0d7203cc2e4897f00fa259a0acc015130625bc0ac88ab111a21145f781ed87e60c920acc923070e21b2029c0530b0a161c0ac850082a716142c385e907fd033623680cd17de161c1cb868e819b168444a829f00a502164cd83c9010902e635382e4810b266c04280b9019a224c1198cd7002a01160fd811702a618f44c8863d0eee01120a9c01503f61e74022893105b222fa022c3f30496381c2ba846d0c8219f435483d106d2135c2b9804501820c040ae8218822f248c16c88b0819b224c00a87af19ae054c2348a590cbe1a3440f8bef053502e64cd80851126335c2018337022e02e40668cac817302e44f940cd802a1684364865d0d721764327868d0bfa03cc27e84eb0b1607b42338549042e10bc14f80cc842f0b2c4a141ed89fa162c275842b06e60c544bc411788060cdc08b89f30816271208bc5a10d721b24346865d17de2674660897a810b021467440cd88b622fa042c99b010a11dc71485b303da119400a82130792055c149886508060cdc2d0822d0ee21ae43ff868d11561b9c4354085819a38a408b899b0a4e16ec10d801500fe085c0de83c90b9e19042328403066e0a4c19a8865010a0aaa10dc21b022f045c30c86050a6d086e10d899b002a085c0de85bb0a4e0a8414982b9066a04447138157043e0cb42e48952854311940ab829305720cd415081111c4d0a86281868f0cc20a8465643c9865e0cb44a441759ada1ba440e85e5083205d437843c788fa0e221b6c0f3195a1dc446781c510f5071e23e813501f6071c112836c877f151c6b6837d03f90c9e0e285a1064d0ec63ff88b08757005446343a38d12196c3cb439d8eb623321cbc66107fd0a461488124870b08943fd429b8536232a1bcccf50571075e00e800d03ad0dce27e8bef0b1610ac4a14371865e0cb4489433d806e0cf20fec1fd0a750c9e364858d03b90c8e0d582168643151c1bb83d902010b2601287c8825b0b2409643178b920c5a18fc229039d0b261178662814b1284052807d86fa2084164859900f9020e1148d5107be020c1c2431b8fca0b7449143198b9220c2186c29506190c5e2768652862b152416542e3908e0b8c3e1431181a6101a105c4ed04150c3627d8904815f13e405742ed8b4217ba0d1c2dd078d04fe2e4866c80fb01f40d1813e82bf057c3c042cf915a13a2165cdeb072e154c34242ab85562502163c5c713410b0e3aa86cc836b16640da42ab927a2464212892c8543161c21580ba81730fcc1f7895480ef01dc05c4129825204940b5810a85231dec0688122851f1dec0934285857204443624231884608c2141cd8f1a7214fa12fc0150bcd088607780f9004d082e2d581df0c2a372a0eac01503ea06a41474085810a0c0c0ea4015802a082c714822104bd02162778085135d099e4f782f913d5097e2d9828b05720444674422d93ae27cc1ac89f0844308445c2420b8d8a00520fec3e5129907563a186f506be1c620a6c243029a21220e8cd4d039f0b443ac82f4839b02d40fc41c982d617c20b2c1c902ca07520e4cc2714ee0d6c6154173897e1c1a0b2c36106a629e20a0cb9706063032099c897077d041e4ed810718520d5c613410786a60d7461640e184fa24e200acce10029036605a8678813b07344e64073865e066a038c5950b260c9a029c6b9112a136c3468428802f02840518564802b001c3d186fd051a16040298023002e0054038831500e6129c6888173014202c40458133077212e46f486ce80e70a3437e805300e234ec18f8015002e008c2c0800700e62b040b980b1026603842508457092901ce03886fd00a60a341f18073048636f426440738dfa014c038831f002a005c10580070b02005400b86fd00a601c414680231a7614541f18073026602c435f856480e70a3469d83210f5203840588173158214546e04071802a005c1c686fd00a6008c146800700e6129c42c809d01b204cc0858421092a041c0b081411582001c37e805309021334659831119b60a640fd85c5071208541088127012e0594038819b08d2268c45089a08337260c37f898080e3188c038819b18aa2d9c28382b31219066e4d2856b01920fe432b86550c6217ac163836f05662d920b2c16503360d5c1b18a9683372a8c1ad8c5a82cb31ac6308359155105060a086f105a1058602d819b024d041e23f807281b3001c0398017094e160405881fc813b11d425c809d026501ce00a80170dfa014c2c0800700e6038405880b301b205cc56086bf07121592070c023051a04cc2508421092a132405a83e5158205ca06cccdf023a02c406c85af0b761dca06fc1c9137d036637e80530b02005c00a828d19be33e418c83b90fde1f52039c6fd0f46014c00b8581000e16c403940af845a073a04ec243020d005600b86fd00a6)) (q (ReplayFast.packedGroup 6 0xa5c6b7808a841b0f3429d4209818a1802102c45508a61aea0ffc39f1922122c20186ed066e1a8c7088d92829f053c02b41ef83de050e0ff814284030a340e7415982b225c20d9c1e70366073a0e0c9c1038107fe1b1835b185907ce175862283db120426141d98a8e263a0d6c47f18f606b42e241af82f617ea0d6c5af0a55020e35f8529061e047c10e403b8a8a08a434d82230e423394164803b035e0a540d686f707be020c1c141d7840a1bbc1b183571481071e068877a8123024424440538662014a0e1c1ab03b200545fa41b78486132a0dac50f1b8106661d08374825f04bc26541599326186a0a1ca7906ae29ea090c01504de073c13a8d4e81fb12740a684e710e205b207cc83902b220aa070c22d103103360508d328177085412d409b87b21592047c5390acd00362d0836c80071ad404d800d017603bc07c80cd0e720094118823b011e2e1400183bb0cca03f407485b70a6e06dc152851d081a093c12685c108ca24e42e984b107720fa44bb842d0cb619f43f887331379033600680bb013616dc14580e1019a1942070c3ab0019033608885c081771b14006409b801a026c00a86c501762e1204dc00d0b66005436281211709023e003800c81130fcc33d400d801a000c50280e0801b335c2c4899b001a224c0018198808b172421f400d8776000c4e680031332000c4de808f008a000c0e388930112153c06683f3139225dc05c83450286272c4c3800d1359011600181b5011e266c0228893038626ec4cb8975138e0b0c066809b12c226aa0e1c003137a1fc44cc88c9127225dc1f986de836b023c38582e9000627344de8999139202e44e5408f8776023a0ccc999139a25dc4ac87f71391052e2e48498828712d420885a919ba0d1433386690da619c433f832906d504562e48988811f000c502808f01c324e43d088c88137172425a85db1429023e66b8003140a266c4de85890b66000c04d8893139a000c047887907e6033402280e1119224e44cc89c912ee0a4c13e83450dbe219434189f70fe212cc20181430e7d038635c85d90f2624e204dc0030b122734001804507e6026a066c46d0a35026e066808f013621e2066c5c91359026e0708d8481031fc446480ed12ed01162d185a511510036194814a8007003437e8002801b000c053809b001a007402281d7019a0454669805d010104560228a050006075c12a899b0776083412440cd8006011437d408183e6063a001c3bb0b66011400186c5170a02ec04085c1170a001c0de866508ca11dc08a827b0b4203342e581fe822b0e4c4b740cd8ffe207c16e87e6817716cc66985c102220452040c5b30b8203340018b850e72009436280f901de03a41c986650b66011423284770222045411881990102260c179842d0cb619f43fc87a50aed02065c281bd072602040038b85037a19941f985a103da0c6c05d827e83332e1400381bd072625040228923050a0a82090c115022214ac2e1411585160de415b40038b6601144cd812119a6170466b8465000604540cc81b5065e070c45988bf03bb1b941a285a90495070e19782c11262249422e878f0dc906d6419863d1059066615c8826822b16cc2e08cd719a60c2418782f105de066408a80b7036a0c1c0ee40038386281400181210b6617042328cd719a6082445c832f0dca197c46683450b520802104ccd719a60b04496832f05821b9432f868d08ba24f20e1ca050006266c1924003933604846698cd70b6617042328301008a0ab4403832f074619043338695105e20ec20783450b52113c2768c6f06ce11442b6850b096e0fd4135800282b320bc03e883c8243335c4cd80cd008a056450282ab043e0b2c10f82b904f2070c10488b30e6201f46bb88cf0d5215bc2a98120843f1d84413882d065e087a155c315066a0aac1b9c46d05090cd618a832591620b044914315808a0c04236880710360cbc16c815382a60a6a180c04510550b960e1881e85b7054c26d42cb92660b0446042b9914e0b0448e42ab91a20b044a0429b89b6162c3804285865e381c1f986410d5e0da211bc5a100a5033606685b3046e1702125c2010cbd08de14585b307560a12066ca05041a266c1248cd719a616cc2e08465008a0aac14d80cd0582168412582db03fe22c2066c23712460cbc40f888f124e0b7c06642ab8f6a16840ff882a8543204c40f8814849301142d98cd70b82092413cc27905370a6c16088b3103e229a14dc91d04f7207c4924279904e207c416424988ca074c0f682490582092c16d827913ca0ec2125c847103e2112124c2491242207c4954249846e09ec4f281570b42361a11bc85b103e2172116c32f102504ce099840281030cbc40f85030102262210bc5a103fd0836022805e83ff0cbc02941ed905e207c41541dd9322270c03e896e831f063c4ef8a071479063e10481ff041a292a0acce29008a14aa08bc58f1b410426196895d12e5011635a83bb008902962348218810b13b4042407d881e11a40c74045940a16244cd804500fa0cbc00a811680fb335c03e4085838a077203ec893008a02144cd807d02120cbc4b7896507e616844be80b90fae25a4052898082130114197899b130501f6022832f13360114449896f046e0054458810900fa248a084c86b123e22ac0e2827d07e6173c70240b981720f7203ec86d038a) (q (ReplayFast.packedGroup 6 0x24157850702ca1f1406d8b1912da2c72058c2f70c2214ac10880c1033a29045358a61142e069408680b0833b0d144c887870bbe036c3e240c18422067469f835b06aa030460181a5177506761088d3f018206741b08bff034a2ee20cecc05034a2f02016c2f7039a00243088233033a085c6028b5b056205942418211005a2f02119c3450c3a26420cec611068e288c53082b102ca120c1088a4114d608d4093819d080633fc43a42178c220d841ad8bff169a0ac40b2848304222ee4016c02d1a7d0736159850716b6288c1b08b4c80131b74004836106b62f820a3c5dd0b8a35fc0da8017068e0f64679840880cb01940a38c6118960d545544147828e30fc1ad8a8a828f0d4c1b08a9680cb0d34367834f01ce008c059806502160acc5ab8b6f06ba2db2075c19119e6147c4e18d8d0a75039e1a6834f004a073206fcdf1087901d62e0859519e6039c03a80450bba35fc67481470d7e03ac4cf89c9137e21f44e8846b061e0fcc0be84d70cfa381c4be878d0baa31b426180df188d03ae16f8233133e27244df80eb038a11ac10b8c6d128a25f20a3c5dd028e20ea01dc38b00760f7c29986bd1aa1051e03a8ce90bba0af448640e781ce0ca403a80450bba33a40a380eb1391051e03a85dd05be21f2075c0eb0dce21f2075c0eb038a21f2075c6910c560a8c144890c81cf33cc2ee89bf19e6039c35f81471afe1774075804513a20fcc58f846b133d051e20183ad193d03ae073830f065201d414c85c10b2e1774674811901d61e3421b86ed0ba60e2c260824f0492051c16b42499392273c3fa82e101e503ae124804081cf01d414c817f01ce03ac1248339193e32342a783b30efa339412d42499afe33a428f8191141903ae073817f1afe33a4360812881cf17140bf85dd0a561e346bf8ce90e461a8c21b8128815b243415e883a80eb001c2ee88cc808b177403a85c10b2e03a41548045119901d603a80450bba340c049c7f501da25f203ac0e9015a01142ee80e90b82165c15488cd0b8216540748253008a17743fa85a501d217042ca843d065201142ee85b91afe35ec06f8d1905ee03ac17089bf13a2256c4d883f10b9201d426a4045812617042cb80e9055217146bf80e7008a09242948257104a0af44524257849203a405642499afe011407385c10b2e03a415485c50b2a1774674896504a610ec68c8d7b087a174408a83290a561a8c12b821518c6096c12482678bfa266212bc0e9025105fe0e3830e808b039c07480450b82165c15485950bba35fc1a288b10b7235ec21e88c30986187c17e846b18b9011602286bf01ce024c07485c10b2616542ee85a5051233cc0bf8d1912de08b64c18977017213b44c0813f077e25a20bfccf301ce08b40bf896e845b03a40228ce91afe17742e085950126171421e82fd0d4608b40948113042608541a2829f174e0acc596417f92ee04244a44163928e04244ba404581ce024c2e0859701d20aa412b81630b82165c07482a90b2a0bdc2dc8d191af610f41948267063220d440388231062169414e80eb015a20fc1f8804500eb37ec6fc817f00e9099e67485dd0b82165407482550b7235fc6bd84c30126165c15481df057a230c30f846b17f1058e07380930b82165c07482a90b2a058c129825790560af44584163812617042cb80e90552058c3e5425589060c220b1c2bd0f59039e07380ed02c635fc68187e882c717042cb80e90552340c213863d010104e620788c912a221dc1ff40e78b82165c07482a91afe22e431e88c8815b17142e085951a3210f435185291afe33a40b18129022608b2049c5c10b2e03a415485950bba35fc67488f9121a22240498909015a23bc07681390fa6039c47240ad8b723464480810911c9024e2e0859701d20aa467488890b4a35fc47c85951a061f4c07682e111de16e468c8d7b087a240447280ad01260ca412a8df9027a135212ac4b511de35ec47e424d910e03b43e8422d99d208b4185424b944e2a942268a9084930b8c16f82e10f65081e1248a69040e2f1a124c2030865090e2a685290b05006e010801b01f61b02104c15b0411083e001839a82f30f643b3403388e611fc1dd84e909c605cc6498033001e05e408541a98352184434d41bf8c7a25ba0d1c1a30006203443388048347000c34e88d505822212063c5a5018d05c66918cb282c733bc23e82910b2a10f209cc6e50f1e25ca05fc26f19ee095a058c0b11472031453540b1818202fc5c9405f80be20e443c81bf119102b647283f11221014e029821f015a303c5e682af1022014c0568c0f043e2f341578cdf041e046420e88d8815b014c665812b19be03a4146821f0162080c05682f904ce107418182ff13da043429082cd02721e9a056ccdf00a6332c10f8809015a0b32058ccdf00a6332c14c821f17b60be413180ad00a6087c5ed82cd1666058c17386350c620b12056c1711afe180a029c21f063a0e6c65980531a46083a055c911121a155448740538736337c077828d01ea336c0748cb3007e06f437e831d01b21eb43b1882b00a60804555824280a7168c40d80b104e209dc424812b00a61dac05681a3105e11cc41a40538b4602ac2f1883900a6208a121c6130463348c093422d8f8a048a10fc21f06260e6a0f8c26f03e2353a10fc5dd03510876028870e810737a4041408b801e) (ReplayFast.packedGroup 6 0xc480409599ae02942d78cef00062404001809511dd02962b481fb000614ac05280a903ee039c0fa80a1016a0044263840900ba06e2054c56903f614ac0018a730d8e348c069818707e62402052c1fb000601f423e821f0329021604282bd0006335c03e890911de0b9447c409586e62422042c2bd0582000c46c407d88fa00b203acbc5053e2c8201ac031006901b60e2823680cf019c418800311fa01b415e88bc80db019c418800700d9019e4d68de91362005445e8067005a335c23e89890c7a25a2036c2bf125d019e4978003109d0196138806d0c261d2a031c24f038501861ea82050395000603080630e36005437c8001057e1d02031c06100020aec3a0406180061cb2000ccf300ca1e2c003877f005a11f40008cd708ca018c033806100fa19dc2ff8085012a1d4c397895f00ea322c36b4095805a11f43b2841319ae00b423e807d0cee17fc339865d00c601844af83ff106e1b6c473874c810b01f4339865d0e261c4420983ff0e2901f603180670d6e31d43a9406580c60184016800700ca230c66b847d0ed225bc00085d31c4a128436c874912be335441b4065800e01f40328e250dc501f600085d3012a128438d8765005a1194031806101da257c2fc865d0862367c03accd706561d1a032c0070001017e146812080af01b403780a70152158a023c3850055010e16f8084803f0d3417e801e80771acc17e8056806b096c01a87de805b001c0168d7f1172171402180070a5200b440385c50086001c294802d00ea17042c985970bba33a438e888911920d144a881df04161a5467988510d12230c0d4803b08d62f3447088ce8087001c03a802d1afe22e41a280430b82164c2ca85dd119233cc46183f308d6042405c88a3119e0efc30f84c3008b31743678c668087001c468802d9afe011c01689a300be010c234846b0089010e016804700ca0a2402f85a500ea17042c985950bba010c679896f045a058a022ccf312dd010e03a80650512010c03e8047008901f6276832f13ea0292032c047005a33a4488405f808e010c01685c10b2a35fc6cc85d509861e944a280df0806017c5528c6706be311a02fc05f06c20d7454f405f98860d8c54340478b8a011c2948839008e33a415e8908808f17042ca804319e61714294829900ea164c2cb85dd1afe33a402f8ddd0076019403e80b11b961a3c33082bd11f21b9402340b1857a215a03ec2bd1201019603285a50a520a24276882f106a042409f882302ea20c202fc5c10b2a010c67985c50a5201d46bf805f105e20d407c8109128a208a02fcce90b8201d46798595008635fc15e890f120223e403e8047821223bc4a288e480870a642e285dd1afe33a4021852902fe0bf4681801b02521df421b872303a6011c2bd805f03ad011e0218d7f19d21714294817f003604a468182990efa10dc2e940438086011601689cc808700b467480451222011414c85c519d214a40bf80470612153405f8065031e010c164821c80cb14a440840478bba1714674852902fe011414c81d304aa063c408404586520a642e28d7f19d20af4022852902fe340c00d81290efa10dc2e285290e46158403a8d910ed617f2022c28900ea13b4194802d008a17042d385970b2a35fc03285010d2218ac15182e1008e1732032c02d057a20fc0de81c51102019464f854f0471019618785c10b2a177467483370dda130408c80d104a610ec4ca8394808f1fe43cd8d0d04a100b62e2802d00ca011c6798d7f0bba0bf40608075008a17042ca811513220d14234896f020a10dc187817f0226084c058411580ca011c016832900ea17042ca8d7f08d611b44b281350fd20b8408b849f022a099a08bc5c10b2a04166f8843a80cb011c0608289005a0ca403a80451afe33a4082819100ca11ac23687e912ca0b8400d8999025213b408b81c50e0210dc437838b058d0196060802d19e604140c88d7f008a01d414482bd0bba33a43f6883500ca0b8400d89bd0252045c0e28437037a21d464f86ed098104166bf8ce9141903ae1578142808f35fc67480eb141a03ac67980c1005a0ca414c80751afe05f402382bd106a20bc1f981050d5a135a023c191031601d42ee8d7f19d2006c094810b0efa10dc0a385d30b8a084467485dd0c2215a403a85c10b2635fc18484c104ea1bb40238c9f076a08f443a886f017221fa0a3c2fd065215a42e9819d028e07ca0cec3af0805051e1598b5b144e0d1428383590ab2266200dc01b0d4503ae060802d008a171418781c70232044c1098b1105662c1206dc2b1056630bc47a8bec818335fc67488f9005a0ca403a890909da13f4347864519e624042358104805b01d42e085951afe33a401688f9121203044808d990c7a23ba060c10911ca18f44a288ee805b17042ca802d0512169403a80450b2617746bf8ce90182266427680db12ca11b419786a109f9036e4a285d5026a253c08a87e905c217b2060c56907e611ac1a280b9018231541a6834f01ce008c0598bf302160acc5b340c1868a11ac26686cf0faa100c61d84f7128a317411684b5065e11044d640b1961a0acc581402d8532170403a82bd005a16546bf80df19e601964c881bf137900b62b48075008a17042c985dd0b8a35fc674814700ca155c2aa802d1b1e0d341a780230166042c09280eb024d00b6032802d0162)))) (q (q (ReplayFast.packedGroup 6 0xbe33a806117b1001614682a719be00fc003800300be00e40178355000a19d46a781ab1415001614680070006017c06c889f16522cf45ac8b3104c200142b4818e8073002400380151432287401bc30301c100a62dd835106be00dc5118a1b1a7600a415780d9143d00de2dd82b3056229445268d3b01b200a201ac00900060054408401f886a36da006c5c5095633c42e8899b19b6003400f85290b82165401b8035067610dc35182c90fe604a200fc9e3001a17042ca8035086e266c25684ab19e21744351812918c602ea006c00d19b600b4107400d99b612b4016807f028e172425284ab19e214a429385c10b2a164c02480870072007c0da80e9001a0cb40374087805a336c256807f1336051c2e484ab01b21af40068329065a10f4074806f91460c9c43440498b9200b44de88c9139a1fc44ac89390386169409c40398b82165c2ca84a5005a14a425584030a4e336c256807f1336051c2e48cf10b421b0c024803902560b4a024c52719b633c40168329065a10f41a38119009224b444588d3062e245a024c09506a6107201cc5c90b421b0c33787010bfa162c0438484801b051c2e485a10d8619bc2528cf10ba2003438085fd0a76162c0438188806b33c46cc84391c2a251401a80490b8217141c485b30072318c10a839480931afc20140358872251421e8e15006e00d438485d104b6336c3ef40358872366421e8e15006a17042d985af0b2e33c40a385c5005a00e464b809f063a03c414082d2806b0c4c21c85d11c2a366467885c10b5e16cc01a8039805a01241a340378daa00dc01c843c806f1b5401b8437001e01bc2e041c38b92021c25a894f0bda2662037ccf10b6604a201cc03f00720e52035c06b00dd06fe0bd817e832303140c841bd8e0a065a0a2ca59028a31ba0dcc171129906de206811682cb1a3436584fe810f10044cf407b8a9e03f41de405799e2248a005c2290a92015c0db859b052e150404382d50446002c04f807b050205943124087845206dc2cd85490a820c74111800b8a92002c04341b78452152418f8d51014209dc3ca82230a7e002e1bd800a836703f40b883b680cf03f4033416982d20a020d8c583019a159c2be41a98146067c14741a595ee0d64508419d833a2e041b18a2e833b0d5c1ad8a3080df01bc0ba4197832e138a0b1c16309c1065e167817e81bb03741404195889a24b20c8c147022d063e18e80d90811062e15d88cc830f03140a3843a829711ac0a5417f8902132a033c49700cd05d624d806682e30df403341658702019a0b1c4bb00cd056e25e806682a3124403341318262019a0a4c42100cd051e24f8066828712740334053802a014a0a0c1b1028103e628980f8828307a40d9413f80061de209cc18108bd04d623d80fa811b03643df408b878a0f0c5464087811a065a005c0b100de021c1d480270016037404540c5882e019a042c0c5010904864b18980801712ac2b8800a822f1254033411582a2019a084c8c9002a20e2082c7b90fba13a207ec4a100cd03e609a859d08fa11c4256819302920b3c0db40b189f6008411782950162207449440f5849a23aa075c009107d039e0bd82f481bf064c06bc51f008103060bb8cca817f12a42e9406580ca230a05cc7cd01da220a058c2950f81022625a80888153091452c409993ce280428389f6812b050417c82fb1725023e1398617011d02160ad82630412181c04240018002035a042c0010131005e00b855f01360f64245855c805308141a440098012000c01481fb03e10026004802903f6000c03e847d043d0026042800911a2025404288b1005a11fc05488c8812b021404a82bf113101961f987e2806703f40194029801207ec014806508fa278a032c00900ca025415f894100ca025415f892300ca00240fd81ad012a0afc49a8065012a0afc1b9893881530dcc4614065810a001c00488d1010a001c016847f118601f404288c906e622c2014c095057e02140328899012a00a4159820319be29cc0878b4080cb025401482b304062d046858a72805300a402a8a728053025415f80850052019444c40a581b220a2032ca5b00ca043c66f40658052296c04a81fb0006070418e817080531c0c0fd8a5b1a461b1a004c0a9000e02a405885970012171438f8cd3001202a400181d514e500260fd80a90012029405c8cdb19a602a404a82bf0006075442c8371066e081a004c0b10b7602a400181fb0b2e16c4154805319b6334c04a82bf03aa0a9c0048d23021e028c18e8419069e193433a8447123611b44924009815202c42cb82a70006334c0ea85bb03f616c402980f519b602540328029069e02fc0048723017900a6001802880cb000c18e80d900ca05dc1c78200817f002419b83ad017d002600482af02c902fe07582ea8173025415f89388163025415f893919a6025415f893d0b8211dc04a82bf125a02540548cdb057e248c04a895110ee1b92054c095010a0afc44c8095010a334c0168cd700fa11fc46188cd117204e445840a59b4e096463b847f08e60c4c5078d23050e00ca04ac09503f6000c052800708e611fc66d88f911de11a402940a58006021444440958006021444480031202336c477846d012a2444669890d1212335c19781dd11f1025604a8003014a2404235800319de16c447c40a58006029423688ee814b) (q (ReplayFast.packedGroup 6 0x203c400832f05b20b6a03dc00312060aec4624079865e0512037c547036500be00f8057005e11dc037892c80af007c2d780050c96083a017c5dd005d010e00f814111e900be00f804313fa001449e8899127200bc496834518aa0bf401c8c41065e248a017c01f19e2248c197802f053a0a6a021c01f000a010c2d7838918f6068c235846d00ae24b2021c01f000a01e46788473124611b4021407980f2007c496846912460034235800306b60d14225893118f61a940b785950be210ec08c8a2480f3007c49684691246003401c800300ee13440b785f116b2236400f800305660ac45f58c2d04ea039a03bc46b009d01ce00f8005035a068a037c01f08ca11f44918939065e296432f864318de018e00f893c80c301cc04e400b80161f2a02fc625044a0b4200ac0b3014602d41eb801480a7007c002820e809f0014021c01f027e230a01cc00d19e20bf43f0400b803e002c1e3820e806f11ac62a400b9192007c46680370e3a33c445c8899001605f40c088c3003e11f400682cf09c613a41dd8cf1041e31ec6d381730b2e164c1a286cf00b60c4464b821301f602540d781ba8017007c276803711a233c445c85a9113211f4006800b11860eec4448c7b0b2a164c1a28d990daa0ca400d84fd0d0e1a4434986390a16142415785530aaa0c144678851044e1524106400b803e168467888b9113211f4006800300160ca421c814b0189002e00f84ed006e2344251889901e613f4467868900161aa43c98850806f007c23e86bf041d00d623c89b703fe0642019c89d07de232a016c01f1246000c002847306fd00a600f800500060ad200fc07d19ae00a44b2807d19e60c3c0be802912de00b4232803307e6135c3408037003e25f44368977008600d200fc07d19e60c3c0be802912de00b4232803307e6135c340867d003e017c17080370b4a25f44bb812109da0592019c07d00a6260c014c02d19ae33cc2328033009e00a4031832b065e26f44ac8061011200e2014ccf3132200a44cc406394b200d432f404f99e600dc4df8029139100d6321868d17de31bc1f989bc806700b4187811b023e05f40298cd7000600cc0fd80371a06007c23280350ff224444e889cd13460b8414485ab065e13b4027840f04ca16446fb81c500ee2752030c07d006e340c00f802d08ca0014040899912b2367c3308879018e272404480fd1a221cfa021c03700fa25f400f807900860f244c085c90a8e03f42e9405f80fa340c3f240538006020c0194049865e02a201cc0fd193d00ce66b8009105e002403e882b0072002468180330cb2332432f8697081e00fc2d682ad001200dc00f802d08ca02b41a2845105661e6441c4039801200e201fc00900062042019c01f005a119401940379bd2334c0758de900fa002401b803f005220aa01fc0091bd200e66798834806f37a40048838806b340c00f807d130603b43fc403394b21bcc19787aa806316ac2aa84f1068a060a017c32f0ff9007e00f80051191007e00f802f0b12020a017c0050012201a00fc00519e6230c00f8029000a01f4458402987e600b4232870c803f001446840158dd60642003ca23056229e2002c0070006005414680050052338400f82a719be00bc0188d2319b603bc08e809f01a601344248281098e384403d80bc805f00bc66f80050b8a0444019402f803e00a4002802f0b7e06640388da7051a0a9c66f803f003e338400286fd000e000c3138461035602c40e88d4f014209dc046818e805f218400fc00516ba00bc002800319be007c019811d0b89007e66f8111003d00ce0148005000e000c02f803513c200cc5af835916d500d600280070006017c52d8a2b00670acc01a402f800a369c14682a719be00fc00280070006100c0668cd3039e097c03185d3091a028c0d84029800a2d7414682a719be00fc00280070006017c37e80290b5e0d3c05980d90c06070401a40299a76219444f873b01661dd428c4013817e322c2014005802600140018cd7003f337c087810d1b5a0302009c00519be0a34153800700060054077801f005211cc017812702da063437089e30e46345427280131a360d1a017c005051a0a9c66f803f000e000c00a8a0f192600ca014c003000e0014029828d054e017c0148c97013e028c18e85c1001200542d885af006a13241a7864d0cea111c417402999be1bf414682a70006001c00a800519c200a40e781ab0442007c077812702da067c1a0816901aa05241a38d3b0a1a16c41a7402981420e3c118401f99c2336c002828d054e001c00a8db7017a0cdc1ed85930b5e208463f854f193e278c0d483ad09ea15fa002c035051a0a9c66f85bb003e001c001805f08ee31ec23e811d02220014014802f1bda0d6401b82b3055e2d345a180d9113d00de5978be10562227c06c8bd2805f001c001805f051a0a9c66f85bb003e04740888c7b08fa0014014811b08ee01840178b2f17162f841588bd3014a2f1c5f38303032900be004800700060acc1578b27169a2d0c06c831d014a063c2028b3b16a6218c130815d079e040c55a402994420acc527400599be046c088811d01de11dc2dd828d0012001c001805f002a00a400282b3005e0d5451a8037149500be2dd847719be03bc08e81110236000c003828d00be00a400282b10566002400a802f01b2227c5e480371719) (ReplayFast.packedGroup 6 0x6446548333003a02c2020c02d007233c41ac807d00ba01541258119042a061c0748074805b003467881c88023335c028800307121afc002834f005a010400883e901aa1e0c64e87db0326063463d859500ba00a41a2805f00de0cbc61d836503fe19040ed811680df27ec20788870bee1f4202fcb5b05620acc6178bed04ea021a008c041000a1afc1c4800300a200b41a7801100fa2d6c06d80050d7e0e240018041001201f4028802d069e01bc0c9805f0052046403d407d868a017203dcb1d13f6306c05c824d05fe1ffa037c91107e625bc478804911fd010602883890d7e00144cf807b00520cbc02087830012296432f865d0d1a018c02a82d90f3d015646183f3119501061c4899f000a1afc2e28003005201ec1978051005a0d3c0c9818d02c20104004805f0232085403784a7030a138405b817f00a901be19b803316360a7c5dd405f800a049406b834680ab0154037805e80ab0e74197833d015e1dbc14d40418326001435f83890052103c03d832f00a20fa464e8d750c820da402a81250a3e01045a88c47089a0d92016c34f022604340b5810b00360d1c3c18193005a2c6c02e8c3b068a024c466402d805a00a4197807d068a01ee03d807e80fb020458e405180060014028816b00f901ce042805c805b01cc197802c80fb01f4221846900ee17cc014405180060e2435f81fb000a0144004835d06c60d5c03e844308d211ac1a78029001a01dc0c9818d18f60584268859502fe16e40358119016e2764511825d011e0284483890b015217b447180fb0342079c52880c903c602b4306808b0bea0544680819c81930d5c1b180c7819229aa056c25d03f60fe4471865701f6182c0d081e703c62942050c0b7011e097451184d1001a0fbc1f583f702be28bc0a88909121a01b44728bef18fe1a240ec88570d5202ac421408f9446001c159827514a101f63b6805d80ba0292028c00307121afc00283e901aa1e0c64e8cb90fb611cc0c98c7b0b2a164c047899f00a201cc0488439005a0cbc2ac807d0aaa045c0b889a08123267c1f48329075e07fc2ac894d0aaa2682047c6bf0f0631ec2ca80d50fb632e42348029004a10e2042c469005101f62e4899f00e602b42fe4073814a23cc15d88b480a3029402888f6804b0ebc64a4011804a0d2c008406182ea3714123405d91f20aec45c4001859a31745f68b5b18362c740b3826901920002026cd7f19d200141a680230a3e04a2008c4c7003a00441a3804d00ba325c109830d00bf0d1c0268009042614a4002855f0076017c3e38c4b18762f94283890b00fa0aec465405f8abe0d5c6098c3f0ad6066c234846d02aa11cc05580a500a30aec45b403b8abe0d441ae806118c100be05986e102d2058a00ec02f0b7a028c03980a101a602442948ce903ee032c00285c10b2a165c2c9801d001a10e437687890a9615fc04781bb0e46074a00ec03b0042027c6748d7f02160074091402f8006027c01d8051003a048c0108d7f02150076010809f007601cc069802500220074312805f000a03fc05e802e80bf13a437080ba805f009400e8011005d016e234846b12dd012e6208b1b1876305c5d08af100960f1409e808480a301cc069800500760284012801d00220034274805b0c4a0024063873d194202f40fb81a700be03643638050818f01cc02d89e280e7000c04f8d7f00761c1a028c83f07e6230c1cc807280770094051803b1afe0d2201dc0d101aa0144073814f0042007400880c719e200ec11d8516818f131c1a3405181aa03441a384c701ce03540688347018e009400880510a5503a625a804e81cf03540688347004a008400e80110b5e131c11f813a818f009405180e919e20d2467480e719d202842e08597018d03ae15d88f081cf039c0688611064503a606a80d1014600942638347069616d429385c281cf16bc29381ea81130264197832b0111007e00f80e681c3007c0c740b9803e02e206cc01f03a1033600f80d8818f007c0e740c1803e053205fc01f033d02f600f831c8177007c42440b1803e0d02056c01f094502a600f82c2812f007c04b40a5803e24b204cc01f1245023600f89168113007c48a4087803e0bd2041c01f113101fe00f893680fb007c49d4079803e235a039c01f102d01b600f88d8808f007c4a04043803e24e201bc01f127d00be09680468017007c06c812e801300240148053078e11f401c8cf1005e010c15d8005001622e446680f9068a00dc027404380a600240178003000a00a44448cf108fa0f1c00682d911f200e4486834513ee3154235804f121231ec2fe85951ac900fe2a381b8801300bc01f8009000a0aec4038de9005e00fc15d80090212000c002806d005e00fc15d88d1119a0cbc2768bef0ab21a242a985550d52233c63c857310a20bfc29985490452175c38084f90506010c04c406d803e00bc01f82bb0012001466b85290b8a090c23281091172055c197840f13fe136a01fc003000a2224036846900f2103c01f8569005e0024001800500fa01ca03ccde900da11a4001890d00f22422036c00311f200fc01782d90b4611cc23b804f08da27f4237403f8012000c01f806d19ae202a036c003007e01b466b8529048623cc42a832f13fe1a7a036c003007e335c47b403f800600fc488824308d200bc16c80031212215c197806c80fb))) (q (ReplayFast.packedGroup 6 0x232423e84771162012445c400d865e054a005c00900ae00140c5890c8013000400484770149002602b800108ca001403680630106010c14484ed08fa0264207832f0856086c10c400788fe000602980031afe002c1c48063001602941a28001000e002435f87d509ee100c00580a507121b3c027806d08d6011402f80e91b5a0394033400180160294003800900021afc00285c10b2a169c006809f01661f6c271815b0b92104c007804300da020c276828905da0ca4197843901310036005838900c6002c052800d0be602642348007001217140008b7118ee180c1c486cf000a0d1458e8bc1053e020a006c00b014a003c1a2800c801f002c1c48062801b17140068213000e002406985c10b26002c05283890d9e003c00086bf000a010c03680830b420a240088013019a19d2009c7db080e065c01f40118abe00dc2e38555006231842228b60801b0004383400b8022000435f800d017a001c00480cd0fb60384271847300261fac06785c10b2a101c45784390b2e05ec00581af18fe17140028c77002a180c0398137047a1eea00ac0070012003405e80cd0b8a31dc00086bf0fb6038427184730026033c2e08595080e22bc21c8c7f07121af42c981af0bc6165c0bd800b0d9e001402e8073005208f42078015068a017c0558c60802b1dbc3db85f71099004e35f800d017a001c00480cd0fb603842e08595080e000423981bd115e138c00f8275014e05ec1c485930d9e171403881750262004463b87b100b2009a008c0010d7e0034003800901c211cc0bb400d9afe001c004801101a60e243678001012a107400786bf001a005464d83d718f6101c2ca8593002610e421d81ff075e043c0fe80170032112c04889988033269c17c8b22802f0ebc00b86cf012a090404e80910896269c5924013800210740028072801b004402c80070012000435f80050ba200342e0859705a6004c6d6848702450056003800900020e243678095083a005400c844b088e269c5954019800a017200ac6bf000e002400084e30faa00142f8805b00b90046003800900021afc0b98707013e02cc3a287d4801f001435f800f12220aec468400f8d7e011a003cd7f00060fa400083890d7e0014003801509ce13a43dc85c11b56003425481430b2e0d1c631805d010a003c083841d01820224025400f819a06fa003c0050d7e0fa4000810500060052000c003002202d41c486bf000e02fc00783290002157c04d832100360022000c00f0652004400380bf019a1afc00083d308060cfc0158403095e0f4c05185470a762b0409984fb00d100060078011000e02fc00083890d7e002400d80191b1e0ddc01d401b8002001c007801b0d7e00140328089079214d200dc32b07da25ba00cc32910060402007c0070d7e00140078015809e0fcc46889110576011a007c00f0022001c05f80010d7e05f40048c9d07a6100c2578029009e135c33e865b0f0a06dc215400f800200140428cd700b9001e2e08597002203340008193000e006c19b83fb005e0b4a003c193000e00142e2800108e60174042802900220334007832f065600541098113059a03d403c8b1505f22c5a00ac01100020e24026834707f62562007c193000e0014000847300ba02140148011019a02cc615801502160084007802301c5005658d800516a20ac460b82f90171001e002800101be04642e085970b2a004405983890d7e064c0268347193a137c1e9811701ba0062000c00d0006000470e8595087610e408c80148003000c0168011019a001c0008cf10b8a001400e8187024a07b4109805d059a111c326401d81ee02fa00ac011005a04940598e1d0b2e006c07b8019005e0a0400a4019802202cc05d400780060014000838919e201f44864001871200e40068cf100220f04002800100320fa41b1800700060174066802d00ee38740c981790b2a10ec21c801b023200bc0f78a23152e067413680c702bd001e2e2800100320d8c1c4803900220ab4066802d0cea084c0034019800217141c4803919e2004405a86bf000a002464e8019055a03340168675042607e4003836100ba056403b82b107f61bb45a640198022002435f8c9d071200e46788003019a00b400c815911f1006600186bf1222004400480150b920014001890900da22242d0801880030e2401c801101661afc00289f913f6000c066802d185e017c000806d1222222400cc2d905f23612000c5c5071200e40018011005a03346178cf1078200640c980f7024a061c10981ed000100661f48003016600b402f8b5b019a30bc1e080bf18f605e42ca8c610b7209b408c80f1152200bc061815f170500461c486bf03f6001400180510022003401c802d003a064c0c68c7b02c216542dc84390232009401a806b012e02dc004803316b6017c54880c30032054401e8b830d16069200cc039001a01ac05b843903f6313c020813518fe079c1158a3717da30140d280191835010600684390072350c30781a4806700340358439006a33c402e85b90232064c1ac83c500fa0d0c0308151153601046a1803314220e4446f82bb0119010612e81fb071a04d41b781a103ce19240f28a56804b33c4006817f09a200940f0401d8b8a0e24008803919e2014400186bf000a1e0c1d380090082317400e80e9134602941d283f301d5007600680c5022a) (q (ReplayFast.packedGroup 1 0xb6400380010016003423b8998801b013c232847d08ee00344b2400b800211f4005800108ca003c484804911dd003e00482bb000b002c0008465000a) (ReplayFast.packedGroup 0 0x18009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21350 : (runProg 6 (evenMask 217) (s21350,get4 s21350 0) p21350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6687 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h88 h93 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5073,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,Z6687,Z973,Z973⟩,⟨Z2072,Z7661,Z2072,Z2072⟩,Z3469⟩,⟨⟨Z288,(R (R Z5311 u63 63) u127 127),Z288,Z288⟩,⟨Z1203,Z6857,Z1203,Z1203⟩,Z2295,Z3761⟩,⟨⟨(R Z514 u12 12),(R (R Z5493 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1618 28),Z7040,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R Z2585 u54 54),Z4215⟩,⟨⟨Z774,(R (R Z5785 u63 63) u127 127),Z774,Z774⟩,⟨Z1914,Z7378,Z1914,Z1914⟩,(R (R Z2929 u88 88) u128 128),(R Z4650 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5144,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1044 u29 29),Z6756,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2126 121),(R (R Z7725 u52 52) u88 88),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3547⟩,⟨⟨(R u71 Z321 71),Z5370,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1305,(R Z6876 u52 52),Z1305,Z1305⟩,(R u126 Z2382 126),Z3808⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5614,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u65 Z1701 65),Z7167,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2665,Z4334⟩,⟨⟨Z811,(R (R Z5813 u63 63) u127 127),Z811,Z811⟩,⟨Z1952,Z7464,Z1952,Z1952⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5195,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1087,Z6799,Z1087,Z1087⟩,⟨(R Z2188 u122 122),Z7808,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3653⟩,⟨⟨(R u7 Z340 7),Z5400,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1405 28),Z6928,(R u28 Z1405 28),(R u28 Z1405 28)⟩,Z2440,Z3868⟩,⟨⟨(R Z676 u46 46),(R (R Z5651 u63 63) u127 127),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1765,(R (R Z7246 u52 52) u88 88),Z1765,Z1765⟩,(R Z2770 u125 125),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z877,Z5847,Z877,Z877⟩,⟨Z1977,Z7548,Z1977,Z1977⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z4942⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5241 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6822,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2240,Z7829,Z2240,Z2240⟩,Z3713⟩,⟨⟨(R u65 Z422 65),Z5460,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u62 Z1519 62),Z6978,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R Z2501 u128 128),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5755 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1833 36),Z7277,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R Z2873 u127 127),Z4578⟩,⟨⟨Z935,Z6247,Z935,Z935⟩,⟨(R u71 Z2021 71),Z7605,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3355,(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5089,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z981 28),Z6723,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z2081 u100 100),Z7673,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3498⟩,⟨⟨Z293,(R (R Z5326 u63 63) u127 127),Z293,Z293⟩,⟨(R u57 Z1239 57),(R Z6861 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2320 u46 46),Z3776⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),Z7078,(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,(R Z2634 u52 52),Z4239⟩,⟨⟨(R u76 Z785 76),(R (R Z5795 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1922,Z7405,Z1922,Z1922⟩,(R u57 Z2944 57),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5151 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1058 93),Z6761,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2145,Z7771,Z2145,Z2145⟩,Z3569⟩,⟨⟨(R u71 Z326 71),(R Z5376 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6880,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3827⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5621,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1712,Z7195,Z1712,Z1712⟩,(R u124 Z2710 124),Z4358⟩,⟨⟨(R u65 Z840 65),(R Z5824 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z7495,Z1957,Z1957⟩,(R u57 Z3032 57),Z4911⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5201,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u54 54),Z6806,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2196,(R Z7813 u52 52),Z2196,Z2196⟩,Z3665⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),Z6942,(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,(R Z2452 u127 127),Z3876⟩,⟨⟨Z680,(R (R Z5716 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1813 u100 100),Z7262,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u126 Z2807 126),Z4527⟩,⟨⟨Z892,(R (R (R Z5856 u63 63) u114 114) u127 127),Z892,Z892⟩,⟨(R u7 Z1987 7),(R Z7581 u88 88),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62),Z4949⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5267 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6831 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2244 36),(R Z7844 u52 52),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3719⟩,⟨⟨Z440,Z5466,Z440,Z440⟩,⟨(R u93 Z1580 93),(R Z6987 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2506 u128 128),Z4150⟩,⟨⟨(R u71 Z733 71),(R (R Z5767 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u36 Z1844 36) u52 52),Z7284,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,Z2878,Z4595⟩,⟨⟨Z945,Z6471,Z945,Z945⟩,⟨Z2030,(R Z7610 u52 52),Z2030,Z2030⟩,Z3382,(R (R Z5028 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5101 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,Z6727,Z1000,Z1000⟩,⟨(R u57 Z2089 57),(R Z7704 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3517⟩,⟨⟨Z297,Z5345,Z297,Z297⟩,⟨(R u121 Z1271 121),Z6865,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2336,Z3783⟩,⟨⟨(R u76 Z576 76),(R (R Z5507 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1659,Z7103,Z1659,Z1659⟩,Z2647,Z4275⟩,⟨⟨(R u76 Z796 76),(R (R Z5801 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1928,Z7428,Z1928,Z1928⟩,(R u57 Z2948 57),(R Z4682 u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5171 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z6774,Z1072,Z1072⟩,⟨(R Z2162 u46 46),Z7779,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3583⟩,⟨⟨(R u71 Z330 71),(R (R Z5381 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1347 28),Z6895,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2396,Z3831⟩,⟨⟨(R u93 Z644 93),Z5633,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,Z7220,Z1729,Z1729⟩,(R Z2741 u54 54),Z4434⟩,⟨⟨(R u65 Z849 65),(R (R Z5831 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1965,(R Z7516 u88 88),Z1965,Z1965⟩,(R u124 (R u121 Z3047 121) 124),Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5207 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,Z6811,Z1112,Z1112⟩,⟨Z2213,Z7820,Z2213,Z2213⟩,Z3677⟩,⟨⟨(R u71 Z365 71),(R (R Z5416 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6954,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R (R Z2475 u46 46) u64 64),Z3881⟩,⟨⟨Z691,Z5728,Z691,Z691⟩,⟨(R u36 Z1819 36),Z7268,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2821 u114 114),Z4554⟩,⟨⟨Z907,(R (R Z5867 u63 63) u127 127),Z907,Z907⟩,⟨(R u7 Z1997 7),(R (R Z7586 u52 52) u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3207 126),(R Z4960 u114 114)⟩⟩,⟨⟨⟨Z247,(R (R Z5291 u63 63) u127 127),Z247,Z247⟩,⟨(R u71 Z1169 71),(R Z6835 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2272 76),Z3735⟩,⟨⟨(R u76 Z470 76),Z5474,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1585,Z7012,Z1585,Z1585⟩,(R u57 Z2518 57),(R Z4167 u114 114)⟩,⟨⟨(R u71 Z742 71),(R Z5774 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,Z7303,Z1894,Z1894⟩,(R (R Z2902 u54 54) u64 64),Z4607⟩,⟨⟨Z964,Z6603,Z964,Z964⟩,⟨Z2044,(R Z7616 u52 52),Z2044,Z2044⟩,Z3422,(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5121 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1019 u88 88),Z6749,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u121 Z2117 121),(R Z7713 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3531⟩,⟨⟨(R u7 Z317 7),(R (R Z5351 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1288,Z6869,Z1288,Z1288⟩,(R Z2345 u125 125),Z3801⟩,⟨⟨(R u76 Z583 76),(R (R Z5607 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1694 65),Z7145,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2661,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7457,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u121 Z2961 121),Z4698⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z6786,Z1079,Z1079⟩,⟨(R Z2183 u122 122),Z7798,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3619⟩,⟨⟨(R u7 Z335 7),(R (R Z5389 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u92 92),Z6919,(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2428,Z3840⟩,⟨⟨Z654,(R (R (R Z5642 u63 63) u114 114) u127 127),Z654,Z654⟩,⟨(R Z1760 u100 100),(R Z7239 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2761,Z4450⟩,⟨⟨(R u65 Z856 65),(R Z5839 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1972,Z7539,Z1972,Z1972⟩,(R u121 Z3060 121),Z4933⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5236,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1126 u88 88) u94 94),Z6815,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2236,(R Z7825 u52 52),Z2236,Z2236⟩,Z3707⟩,⟨⟨(R u1 Z398 1),(R (R Z5442 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1513 62),Z6974,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2485,Z4095⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1825 36),Z7273,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2854,(R Z4566 u114 114)⟩,⟨⟨(R Z915 u114 114),Z6003,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2013 71),Z7600,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3335,Z4987⟩⟩,⟨⟨⟨Z284,(R (R (R Z5302 u63 63) u114 114) u127 127),Z284,Z284⟩,⟨Z1193,Z6849,Z1193,Z1193⟩,(R u124 Z2280 124),Z3756⟩,⟨⟨(R u76 Z480 76),(R (R Z5480 u63 63) u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1611 28),Z7022,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2550 121),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z5779,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1902,Z7336,Z1902,Z1902⟩,Z2910,(R Z4627 u114 114)⟩,⟨⟨Z969,Z6637,Z969,Z969⟩,⟨Z2054,Z7627,Z2054,Z2054⟩,Z3454,(R (R Z5055 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5075,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z975 28),Z6714,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2077 u100 100),Z7663,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3470⟩,⟨⟨Z289,Z5314,Z289,Z289⟩,⟨Z1204,Z6858,Z1204,Z1204⟩,(R Z2316 u46 46),Z3762⟩,⟨⟨(R Z515 u12 12),(R Z5494 u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1623 28),Z7046,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R Z2586 u52 52) u54 54),Z4223⟩,⟨⟨(R Z779 u12 12),(R (R Z5787 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1919,Z7379,Z1919,Z1919⟩,(R (R Z2930 u88 88) u128 128),(R Z4651 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5147 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,Z6757,Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R Z7727 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3548⟩,⟨⟨(R u71 Z322 71),(R (R Z5372 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1313,Z6877,Z1313,Z1313⟩,(R u126 Z2384 126),Z3809⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z5616 u63 63) u127 127),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u65 Z1703 65),(R Z7191 u88 88),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u124 Z2697 124),Z4342⟩,⟨⟨(R u1 Z814 1),(R (R Z5815 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1953,Z7469,Z1953,Z1953⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5197,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z6800,Z1088,Z1088⟩,⟨Z2189,Z7809,Z2189,Z2189⟩,Z3656⟩,⟨⟨(R u7 Z341 7),(R (R Z5402 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z6931,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,(R Z2448 u127 127),Z3873⟩,⟨⟨(R Z677 u46 46),Z5712,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1767 36),Z7257,(R u36 Z1767 36),(R u36 Z1767 36)⟩,(R Z2771 u125 125),Z4514⟩,⟨⟨Z879,(R (R Z5849 u63 63) u127 127),Z879,Z879⟩,⟨(R u7 Z1981 7),Z7557,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124),Z4943⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5243,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z6823,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2241,(R Z7830 u52 52),Z2241,Z2241⟩,Z3715⟩,⟨⟨(R u65 Z424 65),Z5461,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u62 Z1520 62),Z6979,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2503 u128 128),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u7 Z722 7),Z5757,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1836 36),Z7278,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R Z2875 u127 127),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z938,Z6271,Z938,Z938⟩,⟨(R u71 Z2022 71),Z7607,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3357,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5093,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z6724,Z982,Z982⟩,⟨(R Z2082 u100 100),Z7675,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3501⟩,⟨⟨Z294,Z5341,Z294,Z294⟩,⟨(R u121 Z1265 121),Z6862,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2325,Z3778⟩,⟨⟨Z545,Z5500,Z545,Z545⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7089,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2637 u52 52),Z4243⟩,⟨⟨(R u76 Z790 76),Z5797,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1923,Z7415,Z1923,Z1923⟩,(R u57 Z2945 57),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5156 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1060 93),(R Z6762 u52 52),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z2157 u46 46),Z7772,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3570⟩,⟨⟨(R u71 Z327 71),Z5377,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z6881 u52 52),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 Z2391 126),Z3828⟩,⟨⟨Z599,Z5622,Z599,Z599⟩,⟨(R u36 Z1723 36),Z7199,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R (R Z2715 u100 100) u114 114),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5825 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1959,(R Z7499 u52 52),Z1959,Z1959⟩,(R u57 Z3033 57),(R Z4915 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5202 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u54 54),(R Z6807 u88 88),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2198,Z7814,Z2198,Z2198⟩,Z3671⟩,⟨⟨(R u71 Z361 71),Z5409,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),Z6947,(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,(R Z2453 u127 127),Z3877⟩,⟨⟨Z683,Z5718,Z683,Z683⟩,⟨(R Z1814 u100 100),(R Z7263 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 Z2812 126),(R Z4530 u114 114)⟩,⟨⟨Z895,(R (R (R Z5859 u63 63) u114 114) u127 127),Z895,Z895⟩,⟨(R u7 Z1990 7),(R Z7582 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 Z3183 62),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5272,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z6832 u88 88),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2247 36),Z7845,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3721⟩,⟨⟨Z457,(R Z5467 u114 114),Z457,Z457⟩,⟨(R u93 Z1581 93),(R Z6988 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2507,Z4154⟩,⟨⟨(R u71 Z736 71),Z5770,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R Z7285 u52 52),Z1871,Z1871⟩,Z2888,(R Z4598 u114 114)⟩,⟨⟨Z947,(R Z6519 u88 88),Z947,Z947⟩,⟨(R u36 Z2036 36),Z7613,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3385,Z5038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5117,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z6731,Z1006,Z1006⟩,⟨(R u57 Z2095 57),(R Z7705 u88 88),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3521⟩,⟨⟨Z298,(R Z5346 u114 114),Z298,Z298⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6866,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2339,Z3784⟩,⟨⟨(R u76 Z577 76),Z5598,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1672 1),Z7112,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2649,Z4279⟩,⟨⟨(R u76 Z797 76),(R Z5802 u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1931,(R Z7437 u88 88),Z1931,Z1931⟩,(R u121 Z2955 121),(R Z4683 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5173,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z6775,Z1076,Z1076⟩,⟨Z2173,(R Z7780 u52 52),Z2173,Z2173⟩,Z3585⟩,⟨⟨(R u71 Z331 71),Z5383,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z1349 28),Z6897,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2401,Z3833⟩,⟨⟨Z647,Z5635,Z647,Z647⟩,⟨Z1743,Z7223,Z1743,Z1743⟩,(R Z2743 u54 54),Z4442⟩,⟨⟨(R u65 Z851 65),(R (R Z5834 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1968,(R Z7518 u88 88),Z1968,Z1968⟩,(R u124 (R u121 Z3048 121) 124),Z4928⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5212,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z6812,Z1121,Z1121⟩,⟨Z2217,Z7822,Z2217,Z2217⟩,Z3679⟩,⟨⟨(R u71 Z367 71),Z5432,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z6955,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R (R Z2477 u46 46) u64 64),Z4055⟩,⟨⟨(R Z701 u94 94),(R (R Z5731 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1820 36),Z7269,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2825,Z4555⟩,⟨⟨(R Z912 u114 114),(R (R Z5870 u63 63) u127 127),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u71 Z2007 71),Z7597,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,Z5293,Z267,Z267⟩,⟨(R u71 Z1171 71),(R (R Z6837 u52 52) u88 88),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u124 Z2274 124),Z3737⟩,⟨⟨(R u76 Z477 76),(R Z5475 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1591 93),Z7016,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u121 Z2544 121),Z4170⟩,⟨⟨(R u71 Z745 71),(R Z5775 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1897,Z7314,Z1897,Z1897⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4610⟩,⟨⟨Z966,Z6611,Z966,Z966⟩,⟨(R u36 Z2047 36),Z7623,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3425,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5126 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z6751,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u121 Z2119 121),(R Z7714 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3533⟩,⟨⟨(R u71 Z318 71),Z5363,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u28 Z1299 28),Z6870,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R Z2346 u125 125),Z3803⟩,⟨⟨(R u76 Z585 76),Z5608,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),Z7148,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2662,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u76 Z802 76),Z5807,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R (R Z1949 u46 46) u54 54),Z7460,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u121 Z2962 121),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5186 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1081,Z6788,Z1081,Z1081⟩,⟨(R Z2185 u122 122),Z7799,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3620⟩,⟨⟨(R u7 Z336 7),Z5390,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1395 28),Z6920,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2429,Z3854⟩,⟨⟨Z657,Z5644,Z657,Z657⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z7240 u88 88),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2766 u125 125),Z4455⟩,⟨⟨Z859,(R Z5840 u114 114),Z859,Z859⟩,⟨Z1973,Z7542,Z1973,Z1973⟩,(R u124 Z3105 124),(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5237,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6816 u52 52),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2237,Z7826,Z2237,Z2237⟩,Z3708⟩,⟨⟨(R u65 Z415 65),Z5454,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u62 Z1515 62),Z6975,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2489,(R Z4099 u114 114)⟩,⟨⟨(R u7 Z713 7),(R (R Z5746 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1827 36),Z7274,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2855,(R Z4567 u114 114)⟩,⟨⟨(R Z916 u114 114),Z6039,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u71 Z2016 71),Z7601,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3341,Z4988⟩⟩,⟨⟨⟨Z285,Z5303,Z285,Z285⟩,⟨Z1195,Z6851,Z1195,Z1195⟩,(R u76 Z2281 76),Z3758⟩,⟨⟨(R u76 Z481 76),Z5481,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1612 28),(R Z7025 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2551 121),(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u71 Z751 71),Z5780,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1903,Z7337,Z1903,Z1903⟩,Z2916,Z4635⟩,⟨⟨Z970,Z6639,Z970,Z970⟩,⟨Z2058,(R Z7628 u52 52),Z2058,Z2058⟩,Z3455,Z5057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5081,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z976,Z6717,Z976,Z976⟩,⟨(R Z2078 u100 100),Z7669,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3471⟩,⟨⟨Z291,Z5320,Z291,Z291⟩,⟨Z1207,Z6859,Z1207,Z1207⟩,(R Z2318 u46 46),Z3763⟩,⟨⟨(R Z518 u12 12),(R Z5495 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1630 u64 64),Z7049,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2613,Z4227⟩,⟨⟨(R Z780 u12 12),Z5789,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1920,Z7387,Z1920,Z1920⟩,(R u57 Z2942 57),Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5148,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1054 93),Z6759,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2131,(R (R Z7728 u52 52) u88 88),Z2131,Z2131⟩,Z3566⟩,⟨⟨(R u71 Z324 71),Z5373,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1322,Z6878,Z1322,Z1322⟩,(R u126 Z2386 126),Z3823⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5618,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1704 65),Z7193,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2699,(R Z4346 u114 114)⟩,⟨⟨(R u1 Z817 1),Z5819,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1954,(R Z7490 u88 88),Z1954,Z1954⟩,(R u62 (R u57 Z2972 57) 62),Z4904⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5198,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u54 54),Z6801,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2193,(R Z7810 u52 52),Z2193,Z2193⟩,Z3658⟩,⟨⟨(R u7 Z342 7),(R Z5403 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),Z6934,(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,(R Z2450 u127 127),Z3874⟩,⟨⟨(R Z678 u46 46),Z5713,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u36 Z1773 36),Z7258,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u126 Z2800 126),Z4518⟩,⟨⟨Z882,(R (R Z5851 u63 63) u127 127),Z882,Z882⟩,⟨(R u7 Z1984 7),Z7561,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5246 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z6824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,Z7834,Z2242,Z2242⟩,Z3716⟩,⟨⟨(R u65 Z428 65),(R (R Z5463 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z6980 u52 52),Z1553,Z1553⟩,(R Z2504 u128 128),Z4123⟩,⟨⟨(R u7 Z723 7),(R (R Z5760 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u36 Z1839 36) u52 52),Z7279,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R Z2876 u127 127),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z940,(R Z6359 u88 88),Z940,Z940⟩,⟨(R u71 Z2023 71),Z7608,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373,(R (R Z5020 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5095,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z984 28),Z6725,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2083,(R Z7698 u88 88),Z2083,Z2083⟩,Z3503⟩,⟨⟨Z295,Z5342,Z295,Z295⟩,⟨(R u121 (R u93 Z1268 93) 121),Z6863,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2330,Z3780⟩,⟨⟨(R u76 Z573 76),(R (R Z5502 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),Z7100,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,Z2642,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u76 Z791 76),Z5798,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1924,Z7416,Z1924,Z1924⟩,(R u57 Z2946 57),(R Z4674 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5158,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1064 93),Z6771,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2159 u46 46),Z7777,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3581⟩,⟨⟨(R u71 Z328 71),Z5378,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z6888,Z1341,Z1341⟩,(R u126 Z2393 126),Z3829⟩,⟨⟨(R u93 Z631 93),(R (R Z5624 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1724 36),Z7208,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2719,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1961,Z7506,Z1961,Z1961⟩,(R u57 Z3034 57),(R (R Z4920 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z6809,Z1108,Z1108⟩,⟨Z2207,Z7818,Z2207,Z2207⟩,Z3674⟩,⟨⟨(R u71 Z362 71),(R (R Z5411 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1484 93),Z6952,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2454,Z3878⟩,⟨⟨Z685,Z5721,Z685,Z685⟩,⟨(R Z1815 u100 100),Z7265,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u126 Z2813 126),(R Z4531 u114 114)⟩,⟨⟨Z901,(R (R (R Z5861 u63 63) u114 114) u127 127),Z901,Z901⟩,⟨(R u7 Z1992 7),(R Z7584 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3190 62),Z4953⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5276 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z6833 u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2253 36),Z7847,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3722⟩,⟨⟨Z459,Z5470,Z459,Z459⟩,⟨(R u93 Z1582 93),Z7003,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u57 Z2509 57),Z4162⟩,⟨⟨(R u71 Z739 71),Z5771,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1879,Z7286,Z1879,Z1879⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4599 u114 114)⟩,⟨⟨Z952,Z6585,Z952,Z952⟩,⟨(R u36 Z2041 36),Z7614,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3386,(R (R Z5041 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5118,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1012,Z6740,Z1012,Z1012⟩,⟨(R u121 Z2112 121),(R Z7707 u88 88),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3527⟩,⟨⟨(R u7 Z302 7),Z5348,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6867 u52 52),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2342 u125 125),Z3786⟩,⟨⟨(R u76 Z579 76),(R Z5602 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1689 65),(R Z7124 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2656,(R Z4291 u114 114)⟩,⟨⟨Z798,(R Z5803 u114 114),Z798,Z798⟩,⟨Z1937,(R Z7440 u88 88),Z1937,Z1937⟩,(R u121 Z2956 121),(R (R (R Z4690 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5177 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6780,Z1077,Z1077⟩,⟨Z2177,Z7787,Z2177,Z2177⟩,Z3609⟩,⟨⟨(R u71 Z332 71),(R Z5384 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1389 u92 92),Z6909,(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2402,Z3837⟩,⟨⟨Z652,(R (R Z5637 u63 63) u127 127),Z652,Z652⟩,⟨Z1756,Z7224,Z1756,Z1756⟩,(R Z2744 u54 54),(R Z4446 u114 114)⟩,⟨⟨(R u65 Z853 65),(R (R Z5836 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,(R (R Z7520 u52 52) u88 88),Z1969,Z1969⟩,(R u121 Z3058 121),(R Z4931 u114 114)⟩⟩,⟨⟨⟨Z141,Z5213,Z141,Z141⟩,⟨(R (R Z1123 u88 88) u94 94),Z6813,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2223,Z7823,Z2223,Z2223⟩,Z3690⟩,⟨⟨(R u71 Z369 71),Z5436,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6965,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2478 u46 46) u64 64),Z4083⟩,⟨⟨(R Z702 u94 94),(R (R Z5737 u63 63) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1822 36),(R Z7270 u52 52),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2826,Z4559⟩,⟨⟨(R Z913 u114 114),Z5959,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u71 Z2010 71),Z7598,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3326,Z4981⟩⟩,⟨⟨⟨Z268,(R (R Z5297 u63 63) u127 127),Z268,Z268⟩,⟨(R u71 Z1172 71),(R Z6838 u88 88),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2275 76),Z3739⟩,⟨⟨(R u76 Z478 76),Z5477,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1604 u127 127),Z7017,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2547 121),Z4178⟩,⟨⟨(R u71 Z746 71),(R Z5776 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,Z7326,Z1899,Z1899⟩,Z2905,(R (R Z4618 u63 63) u127 127)⟩,⟨⟨Z967,Z6615,Z967,Z967⟩,⟨(R u36 Z2048 36),Z7624,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3427,(R (R Z5050 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5138,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z6753 u88 88),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u121 Z2121 121),(R Z7715 u88 88),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3534⟩,⟨⟨(R u71 Z319 71),Z5368,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1300 28),Z6874,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u126 Z2377 126),Z3805⟩,⟨⟨(R u76 Z587 76),Z5610,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),Z7154,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2663,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u76 Z803 76),Z5808,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1950 u46 46) u54 54),Z7461,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2963 121),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5189 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,Z6793,Z1082,Z1082⟩,⟨(R Z2186 u122 122),(R Z7801 u52 52),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3642⟩,⟨⟨(R u7 Z337 7),(R (R Z5396 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1396 28),Z6925,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2431,Z3861⟩,⟨⟨Z663,(R (R Z5646 u63 63) u127 127),Z663,Z663⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z7241 u88 88),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2767 u125 125),Z4458⟩,⟨⟨Z864,(R (R (R Z5842 u63 63) u114 114) u127 127),Z864,Z864⟩,⟨Z1974,Z7543,Z1974,Z1974⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128),Z4939⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5238,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1129,Z6817,Z1129,Z1129⟩,⟨Z2238,Z7827,Z2238,Z2238⟩,Z3710⟩,⟨⟨(R u65 Z418 65),(R Z5458 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u62 Z1516 62),Z6976,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2491,Z4107⟩,⟨⟨(R u7 Z714 7),(R (R Z5749 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1829 36),Z7275,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2864,Z4570⟩,⟨⟨Z922,Z6071,Z922,Z922⟩,⟨(R u71 Z2018 71),Z7602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨Z286,(R (R Z5306 u63 63) u127 127),Z286,Z286⟩,⟨Z1197,Z6852,Z1197,Z1197⟩,(R u124 (R u76 Z2284 76) 124),Z3759⟩,⟨⟨(R u76 Z482 76),(R (R Z5487 u63 63) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1614,Z7026,Z1614,Z1614⟩,(R (R Z2581 u52 52) u54 54),Z4203⟩,⟨⟨Z758,(R (R Z5782 u63 63) u127 127),Z758,Z758⟩,⟨Z1905,Z7338,Z1905,Z1905⟩,(R (R Z2926 u88 88) u128 128),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨Z971,Z6675,Z971,Z971⟩,⟨Z2059,(R Z7639 u88 88),Z2059,Z2059⟩,Z3456,Z5060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5087 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u28 Z978 28),Z6719,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2079 u100 100),Z7672,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3472⟩,⟨⟨Z292,(R Z5321 u114 114),Z292,Z292⟩,⟨Z1235,Z6860,Z1235,Z1235⟩,(R Z2319 u46 46),Z3775⟩,⟨⟨(R u76 Z526 76),(R Z5496 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),Z7064,(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,Z2632,(R Z4231 u114 114)⟩,⟨⟨(R Z783 u12 12),Z5793,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1921,Z7388,Z1921,Z1921⟩,(R u57 Z2943 57),Z4659⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5150,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1056,Z6760,Z1056,Z1056⟩,⟨Z2136,Z7769,Z2136,Z2136⟩,Z3568⟩,⟨⟨(R u71 Z325 71),Z5375,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z6879 u52 52),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u126 Z2388 126),Z3826⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5620,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1706,Z7194,Z1706,Z1706⟩,(R u124 Z2701 124),Z4350⟩,⟨⟨(R u1 Z823 1),(R (R Z5822 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1956,Z7494,Z1956,Z1956⟩,Z3018,Z4906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u54 54),Z6802,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2194,Z7812,Z2194,Z2194⟩,Z3663⟩,⟨⟨(R u7 Z343 7),(R Z5404 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z6940,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,(R Z2451 u127 127),Z3875⟩,⟨⟨Z679,Z5714,Z679,Z679⟩,⟨Z1791,Z7261,Z1791,Z1791⟩,(R u126 Z2806 126),Z4519⟩,⟨⟨Z891,(R Z5854 u114 114),Z891,Z891⟩,⟨(R u7 Z1986 7),(R Z7580 u88 88),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 (R u57 Z3129 57) 62),Z4948⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5264,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6825,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z7843,Z2243,Z2243⟩,Z3718⟩,⟨⟨(R u65 Z431 65),Z5464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1574 u29 29),(R Z6986 u88 88),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2505 u128 128),Z4130⟩,⟨⟨(R u7 Z725 7),Z5765,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u36 Z1842 36) u52 52),Z7283,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R Z2877 u127 127),Z4594⟩,⟨⟨Z944,Z6431,Z944,Z944⟩,⟨Z2024,Z7609,Z2024,Z2024⟩,Z3375,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5096 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z987 28),Z6726,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u57 Z2086 57),(R Z7701 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3505⟩,⟨⟨Z296,Z5343,Z296,Z296⟩,⟨(R u121 Z1270 121),Z6864,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2334,Z3782⟩,⟨⟨(R u76 Z574 76),(R (R Z5505 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),Z7101,(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,Z2645,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u76 Z795 76),Z5799,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1925,Z7417,Z1925,Z1925⟩,(R u57 Z2947 57),(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5164 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1067 93),Z6772,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2161 u46 46),Z7778,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3582⟩,⟨⟨(R u71 Z329 71),Z5379,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1346 28),Z6889,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2394 126),Z3830⟩,⟨⟨(R u93 Z635 93),(R (R Z5631 u63 63) u127 127),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u36 Z1726 36),Z7219,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2735,Z4430⟩,⟨⟨(R u65 Z847 65),Z5828,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z7508,Z1962,Z1962⟩,(R u124 (R u121 Z3046 121) 124),Z4921⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5204,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1109,Z6810,Z1109,Z1109⟩,⟨Z2210,Z7819,Z2210,Z2210⟩,Z3675⟩,⟨⟨(R u71 Z364 71),(R (R Z5414 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1487 93),Z6953,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2463,Z3879⟩,⟨⟨Z689,(R (R Z5724 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1816 u100 100),Z7267,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u126 Z2818 126),Z4539⟩,⟨⟨Z904,(R (R Z5865 u63 63) u127 127),Z904,Z904⟩,⟨(R u7 Z1995 7),(R Z7585 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5284 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z6834 u88 88),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u124 Z2271 124),Z3733⟩,⟨⟨(R u76 Z469 76),(R (R Z5472 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1584,Z7011,Z1584,Z1584⟩,(R u57 Z2512 57),(R Z4166 u114 114)⟩,⟨⟨(R u71 Z740 71),(R (R Z5773 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1893,Z7289,Z1893,Z1893⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4602⟩,⟨⟨Z958,Z6587,Z958,Z958⟩,⟨(R u36 Z2042 36),Z7615,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3388,(R Z5043 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5120,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z6741,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u121 Z2115 121),(R Z7708 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3530⟩,⟨⟨(R u7 Z308 7),Z5349,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6868,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2344 u125 125),Z3789⟩,⟨⟨(R u76 Z581 76),Z5603,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),Z7141,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2660,Z4294⟩,⟨⟨Z800,(R Z5804 u114 114),Z800,Z800⟩,⟨(R (R Z1945 u46 46) u54 54),Z7454,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u121 Z2957 121),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5179 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1078,Z6785,Z1078,Z1078⟩,⟨Z2180,Z7791,Z2180,Z2180⟩,Z3615⟩,⟨⟨(R u71 Z333 71),Z5387,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1390 u92 92),Z6913,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2408,Z3839⟩,⟨⟨Z653,(R Z5638 u114 114),Z653,Z653⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z7225 u52 52),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2755,(R Z4447 u114 114)⟩,⟨⟨(R u65 Z854 65),(R Z5838 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,Z7533,Z1971,Z1971⟩,(R u121 Z3059 121),Z4932⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5221 u63 63) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1124 u88 88) u94 94),Z6814,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2232,Z7824,Z2232,Z2232⟩,Z3691⟩,⟨⟨(R u1 Z389 1),(R Z5437 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6967,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2480 u46 46) u64 64),Z4087⟩,⟨⟨(R Z703 u94 94),(R Z5739 u114 114),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1823 36),Z7271,(R u36 Z1823 36),(R u36 Z1823 36)⟩,Z2832,Z4562⟩,⟨⟨(R Z914 u114 114),Z5999,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u71 Z2012 71),Z7599,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3331,(R Z4985 u114 114)⟩⟩,⟨⟨⟨Z270,(R Z5299 u114 114),Z270,Z270⟩,⟨(R u71 Z1175 71),Z6848,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u124 (R u76 Z2278 76) 124),Z3741⟩,⟨⟨(R u76 Z479 76),Z5478,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1606,Z7018,Z1606,Z1606⟩,(R u121 Z2548 121),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1900,Z7335,Z1900,Z1900⟩,Z2907,(R (R Z4619 u63 63) u127 127)⟩,⟨⟨Z968,Z6635,Z968,Z968⟩,⟨(R u36 Z2049 36),(R Z7625 u52 52),(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3428,(R (R Z5053 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5142 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z6755,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R Z7723 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3545⟩,⟨⟨(R u71 Z320 71),Z5369,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1302 28),Z6875,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 Z2380 126),Z3806⟩,⟨⟨(R u76 Z590 76),Z5612,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1700 65),Z7163,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2664,Z4330⟩,⟨⟨Z808,(R (R Z5810 u63 63) u127 127),Z808,Z808⟩,⟨Z1951,Z7463,Z1951,Z1951⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4711⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5191 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1084,(R Z6795 u88 88),Z1084,Z1084⟩,⟨(R Z2187 u122 122),Z7802,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3644⟩,⟨⟨(R u7 Z339 7),Z5398,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1399 28),Z6926,(R u28 Z1399 28),(R u28 Z1399 28)⟩,Z2438,Z3866⟩,⟨⟨(R Z675 u46 46),(R (R Z5649 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z7244 u88 88),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2769 u125 125),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z875,(R (R Z5846 u63 63) u127 127),Z875,Z875⟩,⟨Z1975,Z7547,Z1975,Z1975⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z4941⟩⟩,⟨⟨⟨Z194,Z5240,Z194,Z194⟩,⟨(R u7 Z1132 7),Z6821,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,(R Z7828 u52 52),Z2239,Z2239⟩,Z3712⟩,⟨⟨(R u65 Z421 65),Z5459,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u62 Z1518 62),Z6977,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2495,Z4111⟩,⟨⟨(R u7 Z716 7),(R (R Z5751 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1831 36),(R Z7276 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2872 u127 127),Z4575⟩,⟨⟨Z926,Z6079,Z926,Z926⟩,⟨(R u71 Z2019 71),(R Z7603 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3353,(R (R Z5011 u63 63) u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z5309 u63 63) u127 127),Z287,Z287⟩,⟨Z1200,Z6856,Z1200,Z1200⟩,(R u124 (R u76 Z2287 76) 124),Z3760⟩,⟨⟨Z491,(R Z5488 u114 114),Z491,Z491⟩,⟨(R u28 Z1617 28),Z7027,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2582 u52 52) u54 54),Z4211⟩,⟨⟨Z762,Z5783,Z762,Z762⟩,⟨Z1908,Z7377,Z1908,Z1908⟩,(R (R Z2928 u88 88) u128 128),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),(R Z6683 u52 52),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2070,Z7660,Z2070,Z2070⟩,Z3458,(R (R Z5072 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21350 ok21350)
