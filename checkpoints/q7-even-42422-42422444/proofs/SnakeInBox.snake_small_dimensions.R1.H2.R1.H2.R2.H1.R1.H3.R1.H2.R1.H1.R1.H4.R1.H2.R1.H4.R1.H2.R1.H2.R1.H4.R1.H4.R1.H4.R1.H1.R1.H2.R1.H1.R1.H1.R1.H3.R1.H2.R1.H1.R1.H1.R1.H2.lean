import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26726 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618561590) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 7527091336166825705524) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 116556689129556) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058063) (lf 747682203089240090) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1400971) (lf 94568200896536) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 1080962875072053300) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 7231754255613330292744) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712122584) (lf 8781587021274110623786) (lf 16712122584) (lf 16712122584))) (node (node (lf 7748434236364146507923) (lf 9150666008041444212760) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526773) (lf 954868680159297600) (lf 4362526773) (lf 4362526773)) (node (lf 53332690034775) (lf 7231799293808627335180) (lf 53332690034775) (lf 53332690034775)) (lf 3391789)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 15235342531) (lf 136354475212896) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798918) (lf 936830091722489876) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441009))) (node (node (node (lf 1204359) (lf 15435874315) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 116560312827956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 1080981566769725526) (lf 16040845519) (lf 16040845519)) (node (lf 132507057856721) (lf 882802288551657504) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7527046280383705464964) (lf 7084369463003828371480) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 7822338321638029361206) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 6125057697579801018376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 8781623053369664536624) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516071190661) (lf 8855247889082935050268) (lf 99516071190661) (lf 99516071190661)) (node (lf 991297) (lf 105561572720704) (lf 991297) (lf 991297)) (node (lf 1008928926440472734) (lf 747674506507845644) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162439)) (node (node (lf 1286173) (lf 117659287601196) (lf 1286173) (lf 1286173)) (node (lf 12027664488512300269574) (lf 9150539935839179931724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266394278) (lf 7674737328758622568468) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 116555346771979) (lf 9463472261) (lf 9463472261)) (node (lf 401445) (lf 918833288486420532) (lf 401445) (lf 401445)) (node (lf 1080978823360118928) (lf 1035951066711900256) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2023651) (lf 999907975236206624) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (node (lf 12148170899) (lf 100062672404534) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769369) (lf 7969876220142187741192) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293453) (lf 8781650087062056714310) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 954848891365916700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095064) (lf 7231916387398939181068) (lf 123709958095064) (lf 123709958095064)) (lf 3375445)) (node (node (lf 1302559) (lf 918828890439909420) (lf 1302559) (lf 1302559)) (node (lf 99740291179273090748661770) (lf 1035940071595622476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 6494019608349008805910) (lf 61030076801099) (lf 61030076801099)) (lf 864774700399067160))) (node (node (node (lf 1237127) (lf 136347495776267) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1035926877187555380) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 136347898544234) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 8191246172719034187814) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 8265105198911463276568) (lf 14026940553) (lf 14026940553)) (node (lf 4228309031) (lf 116561118134336) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905995) (lf 6051198665889813790732) (lf 52232909905995) (lf 52232909905995)) (lf 3195163)) (node (node (lf 1253401) (lf 9150666010240467468316) (lf 1253401) (lf 1253401)) (node (lf 11806208975238779502624) (lf 14362034262) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 15906709701) (lf 8781587004781436207116) (lf 15906709701) (lf 15906709701)) (lf 3408225)) (node (node (lf 14966841503) (lf 94566456442924) (lf 14966841503) (lf 14966841503)) (node (lf 114912724082829) (lf 1035944469373599828) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 8191237156723686408214) (lf 16175177901) (lf 16175177901)) (lf 1080958477629521964)))) (node (node (node (node (lf 155659) (lf 105562176700480) (lf 155659) (lf 155659)) (node (lf 15235113123) (lf 105565196386356) (lf 15235113123) (lf 15235113123)) (node (lf 6375989319) (lf 117654858448982) (lf 6375989319) (lf 6375989319)) (node (lf 131957436235982) (lf 7305703371390492999706) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 774702707247513624) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 9150449851752004452406) (lf 7449485359) (lf 7449485359)) (node (lf 122610110882003) (lf 8559919828922833928200) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007723) (lf 7969849220534656024624) (lf 1007723) (lf 1007723))) (node (node (lf 46732801155093) (lf 7084324429206577840156) (lf 46732801155093) (lf 46732801155093)) (node (lf 532535) (lf 8855392024062220468288) (lf 532535) (lf 532535)) (node (lf 69825498701855) (lf 7969669056758351577100) (lf 69825498701855) (lf 69825498701855)) (lf 3522869)) (node (node (lf 84122707067016) (lf 105564659515436) (lf 84122707067016) (lf 84122707067016)) (node (lf 1613893) (lf 136354877866086) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 6494019607249497178132) (lf 135805726957799) (lf 135805726957799)) (lf 3359091))) (node (node (node (lf 1335435) (lf 16107266160) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 126455917625396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192721) (lf 1080987063388209242) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 882809985133166624) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 385035) (lf 819738703521300504) (lf 385035) (lf 385035)) (node (lf 132504104607917) (lf 9150503894947532996662) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061472918) (lf 6272640657369000624136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 7969885257028256448574) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819259547) (lf 9150593972437638709312) (lf 12819259547) (lf 12819259547)) (node (lf 53332690018337) (lf 936825693675978764) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 33537051025429) (lf 11543593004) (lf 33537051025429) (lf 33537051025429)) (node (lf 127008023044291) (lf 963882478899740748) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 7969930269934786052116) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 117656200593419) (lf 10000375941) (lf 10000375941)) (node (lf 860197) (lf 8486457135990288580660) (lf 860197) (lf 860197)) (node (lf 5839167571) (lf 1080987063388291168) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 1071971067906097184) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 126454038577176) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 1008906379203444790) (lf 1466531) (lf 1466531)) (node (lf 136904298930391) (lf 8781541966586139164680) (lf 136904298930391) (lf 136904298930391)) (node (lf 3244303) (lf 8781623067663315697738) (lf 3244303) (lf 3244303))) (node (node (lf 100615582834835) (lf 1035913683048022044) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953575607) (lf 13691076684) (lf 12953575607) (lf 12953575607)) (node (lf 1859683) (lf 8560081960708442816524) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 6375612447) (lf 954857686116761644) (lf 6375612447) (lf 6375612447)) (node (lf 112163810721930) (lf 1080976068272013388) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176133265261412394) (lf 7231916392896497319958) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 1008889888475185176))) (node (node (node (lf 9739988966106397196292) (lf 131949851967499) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238057828838834188) (lf 98964502954036) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 117112149942421) (lf 738667312554737676) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 8560262118987189125158) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 83569997987864) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 126456722931776) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765696389844703002650) (lf 7010429357724455305228) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178785)) (node (node (lf 2214797335) (lf 98967589650476) (lf 2214797335) (lf 2214797335)) (node (lf 12953567408) (lf 131955757547606) (lf 12953567408) (lf 12953567408)) (node (lf 129757943185604) (lf 6493929535256949604372) (lf 129757943185604) (lf 129757943185604)) (lf 3424615)) (node (node (lf 53330676293657) (lf 9150593961442522431532) (lf 53330676293657) (lf 53330676293657)) (node (lf 121510062301381) (lf 116556688998484) (lf 121510062301381) (lf 121510062301381)) (node (lf 1957999) (lf 7969885235038023893014) (lf 1957999) (lf 1957999)) (lf 12080701492)))) (node (node (node (node (lf 548883) (lf 14228185172) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 864790090541957172) (lf 11611185315) (lf 11611185315)) (node (lf 14027448519) (lf 8486511197877514797142) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 7969885237237047148570) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112710479126669) (lf 7822230218754297856024) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 117659958689846) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 7969660047360073564168) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711434936395595836) (lf 7674737344151785357360) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 99516071190675) (lf 9150359765465805717532) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120623129) (lf 8265105220901695832128) (lf 8120623129) (lf 8120623129)) (node (lf 105784551419033653416149022) (lf 6125012663782550487052) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309887)) (node (node (lf 118757524684936) (lf 8265006130714777223212) (lf 118757524684936) (lf 118757524684936)) (node (lf 13758931139) (lf 1032298) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 7231916391796985692180) (lf 128108608413863) (lf 128108608413863)) (lf 3506547))) (node (node (node (lf 1597603) (lf 1008918475777507404) (lf 1597603) (lf 1597603)) (node (lf 2617548809) (lf 12080627764) (lf 2617548809) (lf 2617548809)) (node (lf 123709085573325) (lf 1080990361923141722) (lf 123709085573325) (lf 123709085573325)) (node (lf 958563) (lf 1071961172301299744) (lf 958563) (lf 958563))) (node (node (lf 647215) (lf 864774697379168280) (lf 647215) (lf 647215)) (node (lf 131954281685164) (lf 8486457137089800208438) (lf 131954281685164) (lf 131954281685164)) (node (lf 66526426882133) (lf 7674593206973476683784) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761))) (node (node (lf 7822230220957885309074) (lf 126454307012636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12752142490) (lf 1035933475868033088) (lf 12752142490) (lf 12752142490)) (node (lf 1585320401457315872) (lf 7453223273088327909388) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3342667)) (node (node (lf 121506572230805) (lf 7822338316140471222316) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575395639430) (lf 1080976068271882316) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032807) (lf 8781623037976501747732) (lf 8121032807) (lf 8121032807)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 136348770959450) (lf 13221666949) (lf 13221666949)) (node (lf 7046832137) (lf 954862085505450036) (lf 7046832137) (lf 7046832137)) (node (lf 14430150867) (lf 1080987064327864416) (lf 14430150867) (lf 14430150867)) (node (lf 958549) (lf 8191102056431446442020) (lf 958549) (lf 958549))) (node (node (lf 2214731785) (lf 10201579544) (lf 2214731785) (lf 2214731785)) (node (lf 4094074901) (lf 1035927976967716918) (lf 4094074901) (lf 4094074901)) (node (lf 123709622493337) (lf 8191291192222633558024) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227925) (lf 8781650092559614853200) (lf 3227925) (lf 3227925))) (node (node (lf 118209782161559) (lf 1008892085552283676) (lf 118209782161559) (lf 118209782161559)) (node (lf 105565935550622) (lf 117661971955796) (lf 105565935550622) (lf 105565935550622)) (node (lf 1859747) (lf 8781532961585907662860) (lf 1859747) (lf 1859747)) (lf 3391835)) (node (node (lf 4228112407) (lf 963864884297777196) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921869) (lf 1080976069211586636) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194667) (lf 8781442895090918227990) (lf 7584194667) (lf 7584194667)) (lf 1080947482513244184))) (node (node (node (lf 83572078723204) (lf 7084252369413516525592) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119232770189) (lf 1008905281033994292) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573217476) (lf 1044912087216488460) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16577781975) (lf 7231916403891613597738) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 8486511163792654336024) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 12885934144) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305045) (lf 7674512144379207122956) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 5972893719) (lf 8264952087519248678956) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 15435874394) (lf 5033730115) (lf 5033730115)) (node (lf 129757942939812) (lf 6051225691885624573972) (lf 129757942939812) (lf 129757942939812)) (lf 3441003)) (node (node (lf 87046201075363972785569808) (lf 1035922480751755308) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8707800064226900869260) (lf 9150593983432754987092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574823) (lf 8781559988681230073878) (lf 69826572574823) (lf 69826572574823)) (lf 1008905279020367883)))) (node (node (node (node (lf 1138821) (lf 1138778) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 8855301945472603127860) (lf 12148056197) (lf 12148056197)) (node (lf 14966972619) (lf 8855473100950141190230) (lf 14966972619) (lf 14966972619)) (node (lf 13577312604388730732592) (lf 972868784883023904) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 112711552835717) (lf 8486313005409049673752) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703087) (lf 12214681654) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068487) (lf 8191029983444245594120) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826438225983) (lf 7969930285327948841008) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 117110136283283) (lf 7822230220953321111580) (lf 117110136283283) (lf 117110136283283)) (node (lf 434201) (lf 1008911876090445888) (lf 434201) (lf 434201)) (node (lf 123160269340878) (lf 7969687071156861091852) (lf 123160269340878) (lf 123160269340878)) (lf 3547567)) (node (node (lf 10404368998033136959498) (lf 9150449846254446313516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13758931077) (lf 954875277229064268) (lf 13758931077) (lf 13758931077)) (node (lf 135805726941351) (lf 8781442893991406600212) (lf 135805726941351) (lf 135805726941351)) (lf 3424633))) (node (node (node (lf 4630585349) (lf 112159246762060) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 8265060178308352278580) (lf 7046832167) (lf 7046832167)) (node (lf 123709085556881) (lf 8456585306) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 999906875724562464) (lf 811091) (lf 811091))) (node (node (lf 1302673) (lf 8855301930079440338968) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 8265105215404137693238) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882073) (lf 8560054936911655288840) (lf 66526426882073) (lf 66526426882073)) (node (lf 3326217) (lf 8191291226307494019142) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 954848888949997596) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 9150666030031676768320) (lf 4362575917) (lf 4362575917)) (node (lf 123710025212113) (lf 6494019602851450667020) (lf 123710025212113) (lf 123710025212113)) (lf 3211601)) (node (node (lf 120956816408724) (lf 8486421102795223040044) (lf 120956816408724) (lf 120956816408724)) (node (lf 50033081294923) (lf 1008918473831350348) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 936831191234117654) (lf 136905372803303) (lf 136905372803303)) (lf 3473791))) (node (node (node (lf 188423) (lf 126453166194790) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 963869283418030132) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 9150666050922397696102) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 8560054953404329705510) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 954846689926742040) (lf 5436219409) (lf 5436219409)) (node (lf 12148162708) (lf 100064014712886) (lf 12148162708) (lf 12148162708)) (node (lf 1008925627905638552) (lf 8781695088973470040072) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3277079)) (node (node (lf 7895918115861830975622) (lf 1035913684658733084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592289) (lf 14227947604) (lf 4362592289) (lf 4362592289)) (node (lf 15638225061) (lf 7674755338759085572108) (lf 15638225061) (lf 15638225061)) (lf 3277151)) (node (node (lf 12819095707) (lf 1035922479141044268) (lf 12819095707) (lf 12819095707)) (node (lf 12249124497688531386380) (lf 8486466160781729382484) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194605) (lf 8781505945485701529622) (lf 7584194605) (lf 7584194605)) (lf 1008892084880637963))) (node (node (node (lf 352267) (lf 9150287705672744402968) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1080962874132480052) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679573102740) (lf 5682227753418909384712) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2039929) (lf 7674737340853250474026) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 1035911484293300248) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 8486421113790339317824) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 8781316788803793485836) (lf 14832803997) (lf 14832803997)) (lf 3260715)) (node (node (lf 2214797321) (lf 100067101294636) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 1032282) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 792714901499150356) (lf 61029942616103) (lf 61029942616103)) (lf 3309935)) (node (node (lf 3422904355) (lf 9150666019036560490540) (lf 3422904355) (lf 3422904355)) (node (lf 1695823) (lf 9150621005030519259220) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 8191327228716233981974) (lf 69826438324303) (lf 69826438324303)) (lf 1116991672963498036))))) (node (node (node (node (node (lf 155653) (lf 1035927978913873974) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 819754094268170292) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 1080980467258097748) (lf 5302214727) (lf 5302214727)) (node (lf 16108085478) (lf 891797393312579610) (lf 16108085478) (lf 16108085478))) (node (node (lf 1663115) (lf 7527046284777389129752) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 1116991672091082804) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 7453115184498247565320) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905708339416) (lf 8781623050071129653290) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1220629) (lf 1080947481909264408) (lf 1220629) (lf 1220629)) (node (lf 450613) (lf 8265096213702441074752) (lf 450613) (lf 450613)) (node (lf 69825498701915) (lf 7305586270103599759372) (lf 69825498701915) (lf 69825498701915)) (lf 3457325)) (node (node (lf 119307280507029) (lf 819749697295401004) (lf 119307280507029) (lf 119307280507029)) (node (lf 14161633475) (lf 15033417824) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 972858889278324756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457393))) (node (node (node (lf 1335431) (lf 1138794) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1117010363788755030) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 891809487940616224) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046286980976582794) (lf 100065759117336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583834161) (lf 8265060179407863906358) (lf 7583834161) (lf 7583834161)) (node (lf 8191327264458147414166) (lf 7674584199774221926408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 8560289146082511536176) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 9150395794262824747036) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120705049) (lf 8486511185782886891584) (lf 8120705049) (lf 8120705049)) (node (lf 122609909481630) (lf 792710503452639244) (lf 122609909481630) (lf 122609909481630)) (lf 3211591)) (node (node (lf 18143888236565) (lf 11543461932) (lf 18143888236565) (lf 18143888236565)) (node (lf 12027736546106338197510) (lf 954875279644983372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 7969885233938512265236) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 1080980466318344203) (lf 10000343173) (lf 10000343173)) (node (lf 3288637449) (lf 7896161325630509187124) (lf 3288637449) (lf 3288637449)) (node (lf 1080987069898670224) (lf 8855473106447699329120) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 1071965570347876384) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 117657945423896) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 1080963973643976758) (lf 1499315) (lf 1499315)) (node (lf 123709622509781) (lf 8191237149027105013768) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326221) (lf 7969930299621600002122) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546404981246148614) (lf 963856088204754972) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 13690945612) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 7305703363693911605260) (lf 123709958095056) (lf 123709958095056)) (lf 3391829)) (node (node (lf 2214846491) (lf 954857685043019820) (lf 2214846491) (lf 2214846491)) (node (lf 113813212455107) (lf 8855473095452583051340) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 7305676347593705472022) (lf 61030076604459) (lf 61030076604459)) (lf 10201653272))) (node (node (node (lf 1368199) (lf 136348770959466) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 98963160776756) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308434414017740820) (lf 1117024657439916144) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8523800631) (lf 8560199068592405823526) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 9150548914451132366872) (lf 14027202705) (lf 14027202705)) (node (lf 4228309015) (lf 117660629778496) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 6124985642184786214924) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 18143619768341) (lf 1116978477951549468) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953567408) (lf 123159664394326) (lf 12953567408) (lf 12953567408)) (node (lf 15906709669) (lf 8781623033578455236620) (lf 15906709669) (lf 15906709669)) (lf 3490145)) (node (node (lf 53328528793629) (lf 8486511174787770613804) (lf 53328528793629) (lf 53328528793629)) (node (lf 121509793849541) (lf 116555346821204) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 8781532967083465801750) (lf 1941709) (lf 1941709)) (lf 1080958477897957420)))) (node (node (node (node (lf 286731) (lf 1008911876090232839) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 7527136372163099492404) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 1080981565830021206) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 7969786158045244817434) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 6715425574329711493144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 864791192469504054) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748119) (lf 5534689829625983565832) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007707) (lf 8781505959779352690736) (lf 1007707) (lf 1007707))) (node (node (lf 46732801187861) (lf 94568469331996) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705079) (lf 9150539929242110165056) (lf 8120705079) (lf 8120705079)) (node (lf 69825364451415) (lf 8781325796003048243212) (lf 69825364451415) (lf 69825364451415)) (lf 3162431)) (node (node (lf 972861642219094152) (lf 7527136367765052981292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953868503918561476612) (lf 15436071014) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407277777095) (lf 7305676346494193844244) (lf 131407277777095) (lf 131407277777095)) (lf 3391859))) (node (node (node (lf 1597579) (lf 16644104312) (lf 1597579) (lf 1597579)) (node (lf 126456052375686) (lf 12080463924) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396644407632502292496) (lf 1117015860944044122) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1085498367919587504) (lf 891817184522125344) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 647179) (lf 105563317338136) (lf 647179) (lf 647179)) (node (lf 132503030833297) (lf 918834387998048310) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 6494001586253917896712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 7969930293024530235454) (lf 3449251) (lf 3449251))) (node (node (lf 117110136348821) (lf 112160655638556) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819194011) (lf 1008911878103760960) (lf 12819194011) (lf 12819194011)) (node (lf 53332689952801) (lf 972854491231813644) (lf 53332689952801) (lf 53332689952801)) (lf 3342663)) (node (node (lf 18143888187405) (lf 131952938975276) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 1008918473160212556) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 8191291198819703324692) (lf 1908841) (lf 1908841)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 7114276875) (lf 11074117765) (lf 11074117765)) (node (lf 7046733833) (lf 954862084163272756) (lf 7046733833) (lf 7046733833)) (node (lf 6107603027) (lf 1117015860944126048) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 999917870841004064) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 10201415704) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 8855446061760190873654) (lf 1466515) (lf 1466515)) (node (lf 123709622509721) (lf 7674755336560062316552) (lf 123709622509721) (lf 123709622509721)) (node (lf 3260687) (lf 8191327260602071187536) (lf 3260687) (lf 3260687))) (node (node (lf 118207768879251) (lf 85769021243420) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953575583) (lf 131955086458956) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 8781442889593360089100) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 2080595991) (lf 8855392013067104190508) (lf 2080595991) (lf 2080595991)) (node (lf 113263322349706) (lf 1117004865827848268) (lf 113263322349706) (lf 113263322349706)) (node (lf 109412288167125515646877738) (lf 7305703369191469744150) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 1008889885857349643))) (node (node (node (lf 684626317392527492) (lf 136347898544139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90673421238059478307602444) (lf 1008905279691817012) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510599237829) (lf 792710508083281932) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712130791) (lf 8560289140584953397286) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1080947480969560088) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 12885770304) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765696389844702937114) (lf 7231790286609372577804) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211553)) (node (node (lf 48930482233367) (lf 7527082324569524437036) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581232) (lf 136353804124246) (lf 1581232) (lf 1581232)) (node (lf 129757943185572) (lf 7305586274501646270484) (lf 129757943185572) (lf 129757943185572)) (lf 3457383)) (node (node (lf 87045020344130017658339344) (lf 1008900882987483180) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 130306155323589) (lf 8486511196778003169364) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929895) (lf 8191246163922941165590) (lf 62129856929895) (lf 62129856929895)) (lf 12080734260)))) (node (node (node (node (lf 548899) (lf 14362402902) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 8265006135112823734324) (lf 12148056227) (lf 12148056227)) (node (lf 14966989007) (lf 1008923971389489238) (lf 14966989007) (lf 14966989007)) (node (lf 13577312605488510992464) (lf 8781541976481743814682) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112711552868493) (lf 7896017195049270280216) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 12214550582) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 675614713043927048) (lf 119311441649815) (lf 119311441649815)) (node (lf 1941725) (lf 7969885249331675054128) (lf 1941725) (lf 1941725))) (node (node (lf 117108257235091) (lf 774704906270769180) (lf 117108257235091) (lf 117108257235091)) (node (lf 532533) (lf 8486466149786613104704) (lf 532533) (lf 532533)) (node (lf 105785658228184424395685918) (lf 7231817308207136849932) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3350935)) (node (node (lf 118757524668552) (lf 8486367059599694495788) (lf 118757524668552) (lf 118757524668552)) (node (lf 14295802051) (lf 136355548954736) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 7305703368091958116372) (lf 131407143526567) (lf 131407143526567)) (lf 3252619))) (node (node (node (lf 7158066364012550996100) (lf 1008918476045942860) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 7822338320538517733428) (lf 7046750245) (lf 7046750245)) (node (lf 132505178595533) (lf 126452293746778) (lf 132505178595533) (lf 132505178595533)) (node (lf 958547) (lf 891820483057057824) (lf 958547) (lf 958547))) (node (node (lf 81605370723245044590002182) (lf 8265006119719660945432) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131953275011216) (lf 954863183674900534) (lf 131953275011216) (lf 131953275011216)) (node (lf 48934106603545) (lf 8191102041038283653128) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211529) (lf 8191327254005001420868) (lf 3211529) (lf 3211529))) (node (node (lf 7822230218758660702340) (lf 131951865233436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12752076954) (lf 1080969471202246720) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457250336) (lf 8560027917512914272268) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3457357)) (node (node (lf 121506572230797) (lf 7896125292435443646508) (lf 121506572230797) (lf 121506572230797)) (node (lf 1035945575865442438) (lf 1117004865827717196) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8121098345) (lf 792716001010778134) (lf 8121098345) (lf 8121098345)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 9060728922) (lf 13221798021) (lf 13221798021)) (node (lf 860169) (lf 963869282344288308) (lf 860169) (lf 860169)) (node (lf 14295916739) (lf 1117015861346893920) (lf 14295916739) (lf 14295916739)) (node (lf 958517) (lf 8560036937906308562980) (lf 958517) (lf 958517))) (node (node (lf 5435957257) (lf 8265060162915189489688) (lf 5435957257) (lf 5435957257)) (node (lf 93091568025196665124454420) (lf 9150620988537844842550) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 136903762026649) (lf 8191327221019652587528) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162391) (lf 8560289168072744091736) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 14227816532) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7674737324360576057356) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 6375596055) (lf 8265105209906579554348) (lf 6375596055) (lf 6375596055)) (node (lf 42336231399437) (lf 1117004866230616140) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 7674701301061115166742) (lf 7315742797) (lf 7315742797)) (lf 83571944439832))) (node (node (node (lf 83572548509830) (lf 85772107743256) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 792723702222815268) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16577781943) (lf 7305703380186586021930) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 1008889886529028120) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 7822338327135587500096) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 7969660049559096819724) (lf 15101305037) (lf 15101305037)) (lf 3260711)) (node (node (lf 2214797333) (lf 810742498040643628) (lf 2214797333) (lf 2214797333)) (node (lf 5033746499) (lf 868442) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 6125012668180596998164) (lf 1892455) (lf 1892455)) (lf 3457387)) (node (node (lf 1335331) (lf 1080958476085968940) (lf 1335331) (lf 1335331)) (node (lf 8707854109071898132620) (lf 1008922873220038740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 7969930271034297679894) (lf 69826572574767) (lf 69826572574767)) (lf 98963160465419)))) (node (node (node (node (lf 1204357) (lf 15033491552) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 9150449850652492824628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040714443) (lf 1035945570495938646) (lf 16040714443) (lf 16040714443)) (node (lf 132507192074449) (lf 792726996127137824) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 8855247886883911794712) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 131953610063926) (lf 4362477613) (lf 4362477613)) (node (lf 122609976533143) (lf 693629111553441800) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884496544902529118) (lf 8781587024572645507120) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 86321931657349) (lf 810733700873879580) (lf 86321931657349) (lf 86321931657349)) (node (lf 991285) (lf 1035933474257322048) (lf 991285) (lf 991285)) (node (lf 1008928926440472734) (lf 8191048000041778364428) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3178821)) (node (node (lf 10671595675) (lf 864785694911365164) (lf 10671595675) (lf 10671595675)) (node (lf 14295801989) (lf 8265096220299510841420) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 7305793440084505690132) (lf 131407143297191) (lf 131407143297191)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 112159515197516) (lf 1409392645) (lf 1409392645)) (node (lf 319497) (lf 8486421107193269551156) (lf 319497) (lf 319497)) (node (lf 132506252353681) (lf 1117024657037197402) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 1071964470836232224) (lf 811059) (lf 811059))) (node (node (lf 1695889) (lf 9150449835259330035736) (lf 1695889) (lf 1695889)) (node (lf 12282405043) (lf 963870384271835190) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 8560081958509419560968) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 8781587036667273412678) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 8265096193911231774748) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362575901) (lf 1080969472141819968) (lf 4362575901) (lf 4362575901)) (node (lf 123710025179345) (lf 7305676342096147333132) (lf 123710025179345) (lf 123710025179345)) (lf 3244369)) (node (node (lf 120956816408716) (lf 918828889097732140) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829979623499) (lf 8855446073854818779212) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712081641) (lf 972859988789952534) (lf 16712081641) (lf 16712081641)) (lf 3506559))) (node (node (node (lf 319495) (lf 1117019160754192486) (lf 319495) (lf 319495)) (node (lf 10994736874783114616842) (lf 8855401024664405458996) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 963886882651390098) (lf 1117019159881777254) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147479) (lf 8191147093527231856678) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731940489) (lf 954846691000483864) (lf 9731940489) (lf 9731940489)) (node (lf 99517749035156) (lf 1080963974583681078) (lf 99517749035156) (lf 99517749035156)) (node (lf 1117012018962530456) (lf 5534689831825006821388) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3293463)) (node (node (lf 7896026202252887867526) (lf 1080949679992946716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738356162593) (lf 131955623329876) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906660549) (lf 8560199054298754662412) (lf 15906660549) (lf 15906660549)) (lf 3293535)) (node (node (lf 14966579355) (lf 94565114265644) (lf 14966579355) (lf 14966579355)) (node (lf 12249124497688531337228) (lf 963886875604074580) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7315497005) (lf 7305793441184017317910) (lf 7315497005) (lf 7315497005)) (lf 85769020735499))) (node (node (node (lf 614411) (lf 702645113209454616) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 1116991671688314932) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 630578716770140168) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 7969885246033140170794) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161207443) (lf 1080947480969691160) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 918839884214009920) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832738461) (lf 5682272791614206427148) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 48930482233353) (lf 7527091331768779194412) (lf 48930482233353) (lf 48930482233353)) (node (lf 15235326147) (lf 126458870415456) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 855765297221861396) (lf 57731273252903) (lf 57731273252903)) (lf 3342703)) (node (node (lf 11208532131) (lf 1080958477025542188) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 1035944470984310868) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324271) (lf 8560262110191096102934) (lf 69826438324271) (lf 69826438324271)) (lf 98964502642699))))) (node (node (node (node (node (lf 286725) (lf 12886007872) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 8264961099116549947444) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1117009264277127252) (lf 6375989323) (lf 6375989323)) (node (lf 131957436235982) (lf 6494019610548032061466) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155085) (lf 774702705905336344) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 105565330604086) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151174) (lf 7674476113383164837896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712007896) (lf 7305766433879904206896) (lf 16712007896) (lf 16712007896))) (node (node (lf 29139004497941) (lf 1116976278928293912) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421721) (lf 8486457142587358347328) (lf 3691421721) (lf 3691421721)) (node (lf 69825498701911) (lf 7453160222693544607756) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 119307280507017) (lf 8855256905078282829868) (lf 119307280507017) (lf 119307280507017)) (node (lf 15235375299) (lf 15435907174) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643271) (lf 999880487445200916) (lf 128108608643271) (lf 128108608643271)) (lf 3482023))) (node (node (node (lf 1597575) (lf 16107044871) (lf 1597575) (lf 1597575)) (node (lf 100066766635142) (lf 12080332852) (lf 100066766635142) (lf 100066766635142)) (node (lf 62128917192781) (lf 1035951066443415642) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 972874282441244704) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046286980775231620) (lf 819738701105381400) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491191824) (lf 8486421108292781178934) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9076798002144061571222) (lf 8191093033839028895752) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 7305793463174249873470) (lf 3227907) (lf 3227907))) (node (node (lf 117110136316053) (lf 810733703289798684) (lf 117110136316053) (lf 117110136316053)) (node (lf 991257) (lf 1008911876761583680) (lf 991257) (lf 991257)) (node (lf 1843297) (lf 882782497342226444) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 18143888236557) (lf 123156845821996) (lf 18143888236557) (lf 18143888236557)) (node (lf 12027736550504854511622) (lf 963882476483821644) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076843046387410583718) (lf 8781541973183208931348) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 116556688949259) (lf 11074084997) (lf 11074084997)) (node (lf 7046832165) (lf 954862083089530932) (lf 7046832165) (lf 7046832165)) (node (lf 1080987069898653840) (lf 9150621011627589025888) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 972891874627551264) (lf 2023603) (lf 2023603))) (node (node (lf 1695903) (lf 10201284632) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 1116992771199811638) (lf 12282388643) (lf 12282388643)) (node (lf 136903762043093) (lf 7969885227341442498568) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162383) (lf 8191291228506517274698) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181766) (lf 8486466129995403804700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956087) (lf 123158993305676) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709958062288) (lf 7674638245168773726220) (lf 123709958062288) (lf 123709958062288)) (lf 3424597)) (node (node (lf 2214846487) (lf 8265096202707324796972) (lf 2214846487) (lf 2214846487)) (node (lf 927853687049044106) (lf 9150621000632472748108) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609034) (lf 8781415873493153955862) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 963853892201398296))) (node (node (node (lf 1630343) (lf 8456585227) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 1080962874132348980) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 747672312786239496) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 8191291208715307974694) (lf 7986798679) (lf 7986798679))) (node (node (lf 936845489248239752) (lf 963853891597418520) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3691307031) (lf 12885639232) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 6272559594774731063308) (lf 50033349713947) (lf 50033349713947)) (lf 3326235)) (node (node (lf 1677910037) (lf 6715425585324827770924) (lf 1677910037) (lf 1677910037)) (node (lf 12953567408) (lf 126458199326806) (lf 12953567408) (lf 12953567408)) (node (lf 15637979301) (lf 8781650055176219508748) (lf 15637979301) (lf 15637979301)) (lf 3514795)) (node (node (lf 53328528777233) (lf 1008900881645305900) (lf 53328528777233) (lf 53328528777233)) (node (lf 112713566560397) (lf 1080980466318393428) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7453376400973216923670) (lf 1941677) (lf 1941677)) (lf 1116987274916986924)))) (node (node (node (node (lf 548875) (lf 1008911876090232843) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 7822284277342989189172) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 1117010363385856086) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 7453376403172240179226) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 7084360455804573614104) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 112162400469046) (lf 4228243499) (lf 4228243499)) (node (lf 122610110881991) (lf 5682263782215928414216) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007677) (lf 7305793455477668479024) (lf 1007677) (lf 1007677))) (node (node (lf 83417800140907063963435012) (lf 774704903854850076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 450585) (lf 954868682575216704) (lf 450585) (lf 450585)) (node (lf 69825364451407) (lf 693631310576697356) (lf 69825364451407) (lf 69825364451407)) (lf 3244351)) (node (node (lf 118757524684948) (lf 7822284272944942678060) (lf 118757524684948) (lf 118757524684948)) (node (lf 1459208065340948484) (lf 16107044970) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 131407277777063) (lf 8781415872393642328084) (lf 131407277777063) (lf 131407277777063)) (lf 3424627))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 3288653861) (lf 131953475846196) (lf 3288653861) (lf 3288653861)) (node (lf 12396716465226540220432) (lf 123153758814298) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1085498367919390896) (lf 936853181466918944) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385031) (lf 7822284261949826400280) (lf 385031) (lf 385031)) (node (lf 132504104607889) (lf 954863182601158710) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 7305658325498614562824) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 8781623061066245931070) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 10469720092) (lf 117110136283269) (lf 117110136283269)) (node (lf 12013887643) (lf 1035933474525855808) (lf 12013887643) (lf 12013887643)) (node (lf 53332287299617) (lf 999876089398689804) (lf 53332287299617) (lf 53332287299617)) (lf 3195211)) (node (node (lf 10478020865789331144716) (lf 136350985551916) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 963883583311200390) (lf 1035940071327088716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642343) (lf 8781587009179482718228) (lf 66528037642343) (lf 66528037642343)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 131948912263179) (lf 13221601413) (lf 13221601413)) (node (lf 401417) (lf 8855392017465150701620) (lf 401417) (lf 401417)) (node (lf 6107619411) (lf 123153758896224) (lf 6107619411) (lf 6107619411)) (node (lf 135255098540210) (lf 1071975465952673824) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 131951596797976) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 9150593966940080570422) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 8560199052099731406856) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293455) (lf 8560262142076933308496) (lf 3293455) (lf 3293455))) (node (node (lf 100615985504407) (lf 1116978477548650524) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115691372703) (lf 136353133035596) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892579) (lf 7674728317161321299980) (lf 1892579) (lf 1892579)) (lf 3490135)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 1679437) (lf 112158642618444) (lf 1679437) (lf 1679437)) (node (lf 109412288176132714901618730) (lf 7674638250666331865110) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 1035911486239457304))) (node (node (node (lf 684626317392527492) (lf 136348771008632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 8855446060660679245876) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 972854493178429452) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 8781695105466144456742) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 1116976278525394968) (lf 1812127763) (lf 1812127763)) (node (lf 100617327796375) (lf 131954281152576) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388194831515674) (lf 7305577262904345001996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321)) (node (node (lf 1677910025) (lf 7822230229749414133804) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 14362329174) (lf 1597507) (lf 1597507)) (node (lf 127558517031076) (lf 7674521155976508391444) (lf 127558517031076) (lf 127558517031076)) (lf 3359083)) (node (node (lf 87046200935750735069642768) (lf 1035922479409578028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8707854109071898132676) (lf 1008922871877861460) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574827) (lf 8781541974282720559126) (lf 69826572574827) (lf 69826572574827)) (lf 954862082686615563)))) (node (node (node (node (lf 77978150488493595035746308) (lf 737287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8486367063997741006900) (lf 12148121765) (lf 12148121765)) (node (lf 16040730831) (lf 8855446079352376918102) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992432) (lf 7969930273233320935450) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 95118293049477) (lf 810731501850624024) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 7674521149379438624776) (lf 122609976631495) (lf 122609976631495)) (node (lf 1933532) (lf 8781541988576371720240) (lf 1933532) (lf 1933532))) (node (node (lf 99516339626131) (lf 7084360458003596869660) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362510361) (lf 8855401031261475225664) (lf 4362510361) (lf 4362510361)) (node (lf 123710025162959) (lf 7305604284502109274124) (lf 123710025162959) (lf 123710025162959)) (lf 3375425)) (node (node (lf 1269787) (lf 864785693569187884) (lf 1269787) (lf 1269787)) (node (lf 14295867589) (lf 16107159664) (lf 14295867589) (lf 14295867589)) (node (lf 127008828350631) (lf 7674638249566820237332) (lf 127008828350631) (lf 127008828350631)) (lf 3375481))) (node (node (node (lf 1089541) (lf 1080976068271767559) (lf 1089541) (lf 1089541)) (node (lf 401447) (lf 7896125296833490157620) (lf 401447) (lf 401447)) (node (lf 132506252353743) (lf 131948912394330) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 936856480001851424) (lf 974947) (lf 974947))) (node (node (lf 1187979) (lf 8486367048604578218008) (lf 1187979) (lf 1187979)) (node (lf 131954281685136) (lf 954863185017077814) (lf 131954281685136) (lf 131954281685136)) (node (lf 66526963769431) (lf 8560036922513145774088) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 8781623064364780814404) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 136349911810076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11946770586) (lf 1116998268758081600) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401054597152) (lf 6494001588452941152268) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3490125)) (node (node (lf 121506572181645) (lf 918828888023990316) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 112158642487372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145191) (lf 882787994900365334) (lf 16175145191) (lf 16175145191)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 8456454155) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 8265105214304626065460) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 1117019159479009382) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7969930278730879074340) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 918817895323631640) (lf 3288604689) (lf 3288604689)) (node (lf 99517816152213) (lf 1035927978309894198) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930329) (lf 8560262102494514708488) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211543) (lf 8781650096957661364312) (lf 3211543) (lf 3211543))) (node (node (lf 118209782210711) (lf 1008892086894460956) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592317) (lf 123159530176596) (lf 4362592317) (lf 4362592317)) (node (lf 15504007331) (lf 7969885229540465754124) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 6375858207) (lf 963864886713696300) (lf 6375858207) (lf 6375858207)) (node (lf 44535388872717) (lf 963886874530332756) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742765) (lf 7969849206241004863510) (lf 7315742765) (lf 7315742765)) (lf 954848888546885643))) (node (node (node (lf 106507) (lf 7822122132363240767512) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 9150620987438333214772) (lf 130304007577765) (lf 130304007577765)) (node (lf 972894631594852500) (lf 1044931878425788464) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16577650871) (lf 7674638261661448142890) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 918839883140268096) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 8191020978444014092300) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 1677893641) (lf 9150395803058917769260) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 16107044954) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616163) (lf 738671705165398036) (lf 61029942616163) (lf 61029942616163)) (lf 3506539)) (node (node (lf 2617548835) (lf 1116987273641803820) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 1035944469642133588) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324327) (lf 8191291199919214952470) (lf 69826438324327) (lf 69826438324327)) (lf 1080962874132037639)))) (node (node (node (node (lf 1335429) (lf 15033171979) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 864790092957876276) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 1080981565830152278) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074417) (lf 1071950177184858144) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6346382602072256233604) (lf 9150395792063801491480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703085) (lf 136351656640566) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068439) (lf 936823494652723208) (lf 135804653068439) (lf 135804653068439)) (node (lf 14093884496544902529086) (lf 8191327243009885143088) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99516339658901) (lf 8264952078723155656732) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120606745) (lf 105560230543424) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340830) (lf 8781343810401557757964) (lf 123160269340830) (lf 123160269340830)) (lf 3195205)) (node (node (lf 10537361555) (lf 112161729380396) (lf 10537361555) (lf 10537361555)) (node (lf 954875284410613892) (lf 8486457149184428113996) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 8191237155624174780436) (lf 135805189808295) (lf 135805189808295)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 116554273030155) (lf 4630618117) (lf 4630618117)) (node (lf 860199) (lf 918833287144243252) (lf 860199) (lf 860199)) (node (lf 1080987069898670284) (lf 131949851967578) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 679987) (lf 936857579513495584) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 864774699795087384) (lf 1302667) (lf 1302667)) (node (lf 1482931) (lf 1008906378532306998) (lf 1482931) (lf 1482931)) (node (lf 53332287332377) (lf 7453367386077380771848) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 8560262136579375169606) (lf 3195149) (lf 3195149))) (node (node (lf 47830836371475) (lf 954848890023739420) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094074925) (lf 1116998269160849472) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 8781415867995595816972) (lf 123709890961617) (lf 123709890961617)) (lf 3260753)) (node (node (lf 990878240020267148) (lf 8855355984270085161004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 9150593979034708475980) (lf 58829979639883) (lf 58829979639883)) (node (lf 136355549880550) (lf 1071939182068498454) (lf 136355549880550) (lf 136355549880550)) (lf 810731504870522904))) (node (node (node (lf 581639) (lf 131948912394251) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 963869284760207412) (lf 11611234467) (lf 11611234467)) (node (lf 48933972254741) (lf 1117024657037197418) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 8560081975002093977638) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 9150539907251877609496) (lf 11879456909) (lf 11879456909)) (node (lf 12148048020) (lf 1116992771602710582) (lf 12148048020) (lf 12148048020)) (node (lf 1117015867454570648) (lf 5682263784414951669772) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3326231)) (node (node (lf 7896026205551489900678) (lf 1116978477548781596) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575905) (lf 136353669906516) (lf 4362575905) (lf 4362575905)) (node (lf 15906660517) (lf 7969930265536739541004) (lf 15906660517) (lf 15906660517)) (lf 3318163)) (node (node (lf 12819095703) (lf 1080958476085837868) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082885) (lf 9150548947436481200212) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974509) (lf 7453367393773962166294) (lf 1974509) (lf 1974509)) (lf 1116978478823964700))) (node (node (node (lf 1155211) (lf 6641602569237720039448) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 98964503085108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721043) (lf 6124949611188743929864) (lf 52232775721043) (lf 52232775721043)) (node (lf 136905708339416) (lf 8781541985277836836906) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12013756563) (lf 1116976278525526040) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 9150503900445091135552) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1008927826794610844) (lf 675616912067182604) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3326251)) (node (node (lf 5972959257) (lf 7822239236948668891180) (lf 5972959257) (lf 5972959257)) (node (lf 13624729795) (lf 15033253984) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 882786895388737556) (lf 61029808365639) (lf 61029808365639)) (lf 3375473)) (node (node (lf 11476967587) (lf 1116987274044571692) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1080980466318524500) (lf 5436465223) (lf 5436465223)) (node (lf 110620845065368920025317422) (lf 8781623039076013375510) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12214919222))))) (node (node (node (node (node (lf 548869) (lf 12886040640) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 8855256909476329340980) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1035945568885227606) (lf 7449731147) (lf 7449731147)) (node (lf 16108085454) (lf 7305676349792728727578) (lf 16108085454) (lf 16108085454))) (node (node (lf 42334217707533) (lf 8855211858086892765208) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228259887) (lf 8855301946572114755638) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151126) (lf 7969624018563054534664) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040507) (lf 7674701315354766327856) (lf 1040507) (lf 1040507))) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120623157) (lf 954868681233039424) (lf 8120623157) (lf 8120623157)) (node (lf 69825498701903) (lf 7674521151578461880332) (lf 69825498701903) (lf 69825498701903)) (lf 3424565)) (node (node (lf 119307280490633) (lf 819749698637578284) (lf 119307280490633) (lf 119307280490633)) (node (lf 8338874188302428700867) (lf 131956831289446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643239) (lf 1071938082556870676) (lf 128108608643239) (lf 128108608643239)) (lf 3506545))) (node (node (node (lf 1204363) (lf 16107233392) (lf 1204363) (lf 1204363)) (node (lf 126455045701766) (lf 123157382692916) (lf 126455045701766) (lf 126455045701766)) (node (lf 62127843418129) (lf 123152416637018) (lf 62127843418129) (lf 62127843418129)) (node (lf 132506789224625) (lf 1071953475719790624) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 139275) (lf 9150404799263056248856) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 918834386655871030) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076770979996205891734) (lf 8560027915313891016712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3318163) (lf 7674737351848366751806) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 100066027552796) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819259563) (lf 8855446067257749012544) (lf 12819259563) (lf 12819259563)) (node (lf 53332690018385) (lf 891789696731185164) (lf 53332690018385) (lf 53332690018385)) (lf 3260743)) (node (node (lf 15944730714125) (lf 126455380754476) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 8265105227498765598796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 7674755343157132083220) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 117656804606038) (lf 13221568645) (lf 13221568645)) (node (lf 303113) (lf 8265096207105371308084) (lf 303113) (lf 303113)) (node (lf 1728595) (lf 1035951068054077536) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 999913472794427424) (lf 1859795) (lf 1859795))) (node (node (lf 927828394321723526) (lf 123155503644696) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12282388627) (lf 100064014581814) (lf 12282388627) (lf 12282388627)) (node (lf 119311441764505) (lf 8191246156226359771144) (lf 119311441764505) (lf 119311441764505)) (node (lf 3211535) (lf 8191327257303536304202) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 1008892084881145884) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893667069982) (lf 126457528238156) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709823844560) (lf 7969786150348663422988) (lf 123709823844560) (lf 123709823844560)) (lf 3490133)) (node (node (lf 4228128799) (lf 8486457131592242069548) (lf 4228128799) (lf 4228128799)) (node (lf 113263389532298) (lf 1035940072937799756) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288176133265261609002) (lf 7010555464011580047382) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1008889885857349639))) (node (node (node (lf 1122313) (lf 1117024657037197323) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 1116991671688183860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307530389) (lf 1044909888193232904) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 8191327237512327004198) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 1008889885857890328) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 6493920523659648335884) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522845)) (node (node (lf 18143619768329) (lf 7084360466799689891884) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581246) (lf 14362165334) (lf 1581246) (lf 1581246)) (node (lf 15906414757) (lf 675621310113693716) (lf 15906414757) (lf 15906414757)) (lf 3408231)) (node (node (lf 53330676293661) (lf 8855446056262632734764) (lf 53330676293661) (lf 53330676293661)) (node (lf 121509793849485) (lf 1117009263874228308) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 7674737329858134196246) (lf 15906480301) (lf 15906480301)) (lf 819754097288069172)))) (node (node (node (node (lf 286739) (lf 13690830855) (lf 286739) (lf 286739)) (node (lf 3557138469) (lf 7896071253637961613364) (lf 3557138469) (lf 3557138469)) (node (lf 14027448523) (lf 117656200626262) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913489) (lf 7674737332057157451802) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000834017446539126980612) (lf 98966247473176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 116560447045686) (lf 7449468971) (lf 7449468971)) (node (lf 135804653084887) (lf 666607513789169672) (lf 135804653084887) (lf 135804653084887)) (node (lf 892989) (lf 7969876242132420296752) (lf 892989) (lf 892989))) (node (node (lf 86321931657363) (lf 774704904928591900) (lf 86321931657363) (lf 86321931657363)) (node (lf 991287) (lf 963875879414054976) (lf 991287) (lf 991287)) (node (lf 69825364451359) (lf 6051225687487578062860) (lf 69825364451359) (lf 69825364451359)) (lf 3277119)) (node (node (lf 972861642219094152) (lf 864785692495446060) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289283) (lf 16643981418) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805324288199) (lf 7010555462912068419604) (lf 135805324288199) (lf 135805324288199)) (lf 3473779))) (node (node (node (lf 1597587) (lf 1106046) (lf 1597587) (lf 1597587)) (node (lf 319525) (lf 136351522422836) (lf 319525) (lf 319525)) (node (lf 12396716473473078771728) (lf 126450951569498) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1085497268139327664) (lf 972881979022753824) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 385055) (lf 7896071238244798824472) (lf 385055) (lf 385055)) (node (lf 105564995944592) (lf 8265096208204882935862) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348821) (lf 7453232278088559411208) (lf 53332287348821) (lf 53332287348821)) (node (lf 3383707) (lf 8781541999571487998020) (lf 3383707) (lf 3383707))) (node (node (lf 7822122132367603810436) (lf 123155772080156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12752142506) (lf 9150620994035402981440) (lf 12752142506) (lf 12752142506)) (node (lf 1585320401457315920) (lf 1071933684510359564) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244363)) (node (node (lf 86322065875085) (lf 11543756844) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177349128326) (lf 112157300310092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161895) (lf 8191327227616722354196) (lf 7584161895) (lf 7584161895)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 136348502523994) (lf 11074183301) (lf 11074183301)) (node (lf 860209) (lf 9150539922645040398388) (lf 860209) (lf 860209)) (node (lf 6107586579) (lf 9150666047623862812768) (lf 6107586579) (lf 6107586579)) (node (lf 991349) (lf 7674593222366639472676) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 136349643374616) (lf 5435957261) (lf 5435957261)) (node (lf 3557187605) (lf 1008906380545622070) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930389) (lf 7969930263337716285448) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 8781623070961850581072) (lf 3326223) (lf 3326223))) (node (node (lf 118208171548823) (lf 8486511165991677591580) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 13691240524) (lf 12819292319) (lf 12819292319)) (node (lf 1859779) (lf 7969876222341210996748) (lf 1859779) (lf 1859779)) (lf 3359067)) (node (node (lf 6375596059) (lf 954857687458938924) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 7969786155846221561878) (lf 1941613) (lf 1941613)) (lf 83569997447175))) (node (node (node (lf 79174032212100) (lf 6641530511643681980440) (lf 79174032212100) (lf 79174032212100)) (node (lf 130304007577771) (lf 9150593965840568942644) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510330671253) (lf 972854493581082636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 7010555475006696325162) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 83571340165144) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 136352327729216) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825607806998102042) (lf 7453151215494289850380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3277089)) (node (node (lf 48929945346057) (lf 810742496966901804) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 15033172058) (lf 4765294659) (lf 4765294659)) (node (lf 129757540286628) (lf 8781325800401094754324) (lf 129757540286628) (lf 129757540286628)) (lf 3391851)) (node (node (lf 87046201075363972919787536) (lf 8855473077860397006892) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8117504253868195217548) (lf 8855446078252865290324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929839) (lf 7674755344256643710998) (lf 62129856929839) (lf 62129856929839)) (lf 98962086723595)))) (node (node (node (node (lf 1106053) (lf 1106010) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 864790091615698996) (lf 11611185285) (lf 11611185285)) (node (lf 13893198023) (lf 1035945569153761366) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488510795824) (lf 8191327230915257237530) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112710479093893) (lf 8264952076524132401176) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 126456051843126) (lf 1450033) (lf 1450033)) (node (lf 118211661586583) (lf 7969669054559328321544) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975227999) (lf 7969903263730184568880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120705077) (lf 963875881829974080) (lf 8120705077) (lf 8120705077)) (node (lf 123710025162911) (lf 7674539165976971395084) (lf 123710025162911) (lf 123710025162911)) (lf 3408193)) (node (node (lf 10404098780955983101962) (lf 8855301941074556616748) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 117111747289221) (lf 16644030584) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941383) (lf 7969786154746709934100) (lf 135805726941383) (lf 135805726941383)) (lf 3408249))) (node (node (node (lf 2483101701) (lf 1117004867103031372) (lf 2483101701) (lf 2483101701)) (node (lf 3288653833) (lf 918833286070501428) (lf 3288653833) (lf 3288653833)) (node (lf 132506252353741) (lf 136347495776346) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 972885277557686304) (lf 974931) (lf 974931))) (node (node (lf 1187975) (lf 864774698452910104) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 963870381855916086) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 8781397851398063046664) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260681) (lf 7969930297422576746566) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957885309060) (lf 10470015004) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575925) (lf 105561572851776) (lf 4362575925) (lf 4362575925)) (node (lf 123710025212121) (lf 8560036924712169029644) (lf 123710025212121) (lf 123710025212121)) (lf 3178833)) (node (node (lf 86321998758028) (lf 8265060173910305767468) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663051) (lf 8486511192379956658252) (lf 1663051) (lf 1663051)) (node (lf 16712016103) (lf 891795194289324054) (lf 16712016103) (lf 16712016103)) (lf 3441023))) (node (node (node (lf 73735) (lf 123152416636939) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 8486466143189543338036) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14430134467) (lf 126452293779558) (lf 14430134467) (lf 14430134467)) (node (lf 8523817079) (lf 8560289139485441769508) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 7896161310237346398232) (lf 5436088337) (lf 5436088337)) (node (lf 12148162724) (lf 1080963973644107830) (lf 12148162724) (lf 12148162724)) (node (lf 1117015867454570708) (lf 8560289124092278980616) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227927) (lf 8781695132953935151192) (lf 3227927) (lf 3227927))) (node (node (lf 6715326495144419672198) (lf 9150620974244193681436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592305) (lf 126458065109076) (lf 4362592305) (lf 4362592305)) (node (lf 15638225093) (lf 8781541968785162420236) (lf 15638225093) (lf 15638225093)) (lf 3490139)) (node (node (lf 10671579287) (lf 1008900880974168108) (lf 10671579287) (lf 10671579287)) (node (lf 12249124497688531386436) (lf 8265105231896812109908) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194637) (lf 8191210135125922136086) (lf 7584194637) (lf 7584194637)) (lf 85767946993675))) (node (node (node (lf 221195) (lf 8264843990133075312664) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1035926878798266420) (lf 130304007577741) (lf 130304007577741)) (node (lf 990909030104334484) (lf 5460866824533992112136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117028512710705334) (lf 7969786166841337839658) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403111059) (lf 1008889887871205400) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 8265060184905422045248) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832804045) (lf 8559955859918876213260) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 5972893717) (lf 810742499382820908) (lf 5972893717) (lf 5972893717)) (node (lf 13624713411) (lf 16643981402) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 747678904554356756) (lf 61029942616135) (lf 61029942616135)) (lf 3285391)) (node (node (lf 2886000675) (lf 94566456573996) (lf 2886000675) (lf 2886000675)) (node (lf 8707854109071898083468) (lf 8855473099850629562452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 61030076833839) (lf 8781587010278994346006) (lf 61030076833839) (lf 61030076833839)) (lf 1080962874132037643)))) (node (node (node (node (lf 1597573) (lf 15436144742) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 112162266251316) (lf 6912663591) (lf 6912663591)) (node (lf 16040714439) (lf 117656200757334) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 855780690384781344) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7526974222789667537028) (lf 810731504266543128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 12214845494) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116066455) (lf 972852292208558088) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 8560262124484747264048) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117108525703317) (lf 810733701947621404) (lf 117108525703317) (lf 117108525703317)) (node (lf 532505) (lf 1116998268757950528) (lf 532505) (lf 532505)) (node (lf 123160269275294) (lf 738667307118886924) (lf 123160269275294) (lf 123160269275294)) (lf 3227973)) (node (node (lf 711654513434574986) (lf 116559775957036) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56630687883331) (lf 954875278302806092) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394310) (lf 8781532965983954173972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 1008922871206674443) (lf 4630683653) (lf 4630683653)) (node (lf 7046750217) (lf 9150503893848021368884) (lf 7046750217) (lf 7046750217)) (node (lf 1008921229322190992) (lf 136347898544218) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 111830139851395718072385586) (lf 972886377069330464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 112160387203096) (lf 1695883) (lf 1695883)) (node (lf 12148170915) (lf 1035927976699183158) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 8781623065464292442182) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 8855392004271011168284) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074909) (lf 116561923440716) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 7010555458514021908492) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3342673)) (node (node (lf 120956816359564) (lf 9150503889449974857772) (lf 120956816359564) (lf 120956816359564)) (node (lf 99739700883462732043010058) (lf 1008918475173527628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030211084387) (lf 8191102048734865047574) (lf 61030211084387) (lf 61030211084387)) (lf 819738704125280280))) (node (node (node (lf 1122439) (lf 136347495776263) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 1008905279020679220) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544308436063486623812) (lf 131949851967594) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8523800679) (lf 8191210143922015158310) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 963853889181499416) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 112163071557696) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554264) (lf 666609712812425228) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3162395)) (node (node (lf 7896026205551422750854) (lf 85770363551772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362477601) (lf 14228111444) (lf 4362477601) (lf 4362477601)) (node (lf 15235326117) (lf 8191291194421656813580) (lf 15235326117) (lf 15235326117)) (lf 3375457)) (node (node (lf 14966579351) (lf 1116987273641672748) (lf 14966579351) (lf 14966579351)) (node (lf 121510062301387) (lf 1008922871206723668) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177933) (lf 7674728322658879438870) (lf 16175177933) (lf 16175177933)) (lf 85770362912779))) (node (node (node (lf 1269899) (lf 7084324427007554584600) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 9150666023434607001652) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775721031) (lf 6493884492663606050824) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712122600) (lf 8191291210914331230250) (lf 16712122600) (lf 16712122600))) (node (node (lf 14161240211) (lf 83571340296216) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 918839885556187200) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 6493929530858903093260) (lf 1826911) (lf 1826911)) (lf 3375405)) (node (node (lf 5972893705) (lf 819749696221659180) (lf 5972893705) (lf 5972893705)) (node (lf 14161600707) (lf 131956428636256) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 891794094777696276) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 12013838499) (lf 100067638165556) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 1117009263874359380) (lf 6376005711) (lf 6376005711)) (node (lf 110621361578709332299202606) (lf 738675003700281370) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 963870384875814966))))))
set_option maxRecDepth 524288 in
private def p26726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d763ae87788eb31ddc3ac46ef8eee1bba351c7a10d451a463d786908f4b1eb434847918f4a1a423c7c7ab0d2118fe3c8863e8d4b1e3c31f40158d4a0052351c6a300293e1e07680591f0d3d5e27c8f569f8b1a2c7e2469f8d0e1a7a103c66d040d3bfe0328efe814b01f405240a180fa0282112c06304490f1604183c48793020c1e4422980c608a2113c063044d08ae031822a84bf020412f43af80ca0eba0abc06102ad0576030815c82bf01840af407380be01ca04fc07d013d027603e809c814701f4051415b80c2056a0acc06102b13b7e03f8ede833f01fc0cf43b180ca0ec21d9c06507650eb603283ac8cfb19ac33e4f2386fa3c8a803c5e30d291c0e3c2870280db010402f806c876b01941da47118eba1c42398c7130e613cc60228f308dbf1e7c36f416381d2058c09f500580fe076c7fb5003808a3c32800c96f13be0c5c4c74fff8c4e037c1b382b49ffb011c78044e589ca1e22365c0db00823c2a059c6cb01653fee06f8fa89ff3038c20880c69fef038c7fac413018d3fce2418ba49f53008c00e806e8e433ea404746c980ae1b24059471b8c2210b2364c0570d911b5e38d87208d93089436482df0dad3fc62828c069fdf3e143584fed80ae01ec7d38fdc9f871b843914f919f8607ba392c0e30e491cb63d0872c8e4b020406343c781060f1a155c2ab018d1b160598f91028101a605986c50d921e7c3c986b10e4a01a400383a08797020c1e54feb80c6031a359c6b30e3b1e8438e838c9fc7073403b8fe29fd314942154fe78a4a10ba7f2c4130a453f8e07682e71de53f862f58b909fbf02ec15a471b8f3e1c6c1c64fdd87f6015c1b983a29fb7015c1d14fd981661b143cf873708593f5e2da862e8d9f1b3c0594fd580ae059c0a044a98a5612a236bc7930dad3f4e36280b28f171e9c3c5863e9fa3189c15a4fcf80ae01a2387c7770e1d1bce05986f303dd1bee3ae86fa9f9b01840ef849102b11c7e3c9871e8e571c4c3954fa99f5202ca363c6c701653e0e0598f83032d12a6059842f09521b127e5c04f1f9307ec10d4fc781720aba7e2c44d0a0213a212bc07904ad3f0e7c986ec9f5716dc33f427380fa03741398faa8d531aa439f4fc18d221e5c3d387a49f7f0d0c1b34fbd8f6a1d463d387508f331e6c3cc46cd8d9a02ca3a6c74d0eca1eea3a1c7a70e853eee08e82d88d3f1984282869e8f471e8c34847b18f661ec47b54fb9882a031a7dbc4210a3d3ed602180709f6701140384fb183ee15fc11046f18f261bc235ac7930d693bce02c80b31f22051a35ec7a10d791e2631f86911de61e227d7c69f1f5b1a4477987b08f531ea43484fab8096027237bc7a10ded3ea6362879f0d753e9e39586a981661aa43674fa58d9202ca7d1c36f1f4302cc1d186c91f3f1e4c3924f9d86e6120c1d346d78dae04fa7cdc0ed1f1d3e660228f029f2f01147854f8d9f1a02ca7cacf9101653e3e7c780b29f271e4c36b4f918dae1e4c3644f8f8d963cac09f4f8d8d9a1c1615286a78d4e1c127c5c5ed113d1b4e3cf86d29f130e242b74f87839604fa035c05f00d51b863d086e09f0b1e7c3904f838dc21e843634f8183d63dee05986f39ef61ba236cc6d90eee1bca7bfc6d30f3e1ac237ac6a70de93df63da876f8f4e1dba7bdc79f0d893de603181fb04493dde03181fb044d3dd63dc87838c2a1ab6356878280db036c0364f738cae1a74771cee30cf53dc600f803104351abe0238f028d571ec43db86af0d561df43b48615046a160a7b7c41d0a45081e2628680840b0814103864c9edb054417d409181220fda7b5c6571ea53da608e8f5985760b62299c6910a663d643d24f678cde1a027adcf5b0a613d9679280329ec719b426686809ec3198c34f4f5f823a3d7615e82d89eb71d0c7acc7a70ec13d5e08f81b89eab114426384f9023e11ca7a9c6870d3d3d4615e8f4f824a0b623c6c78d0c7d1d163cd87449e9b16e47a5c66b0cfd1d3e3d9874e9e931d3c3d987948cfb16e433e4f478c7e1d4c3cd878c9e8b1d043a4c7b30e913d0e19883330592097a383c79b0e0d3d0615680c69e7f19a425b813b090d3cf627b85e3072a0fb2222c6870d36184c3d887b30ef910f621e80bb08893cee2b4869308e13ce600d802f07393cde0ff81fd06693cd619a8f33810207f412f4f3180be037c035407180be01c2797c083082e0df41e5470b8f3e1c2a796c7271e571ddc36c4585875e16142c7864c9e530af416b4f27817e030c0194f2583fe08043264f2380ca105c1d64f218cda146278fc6291e3b10840634f1b81ea116a78cc4f307e53c5e320864709493c5633586829e2700bc1bc837b026a0b543264f1181de04ba787c4f307ed3c3602f80df00dd3c2e02f806e89531e7c39b44a38952190c2514f098a721a52783c413088602e428f4f05882214760328375075d146628e80c50a313c0e02f80e100dd3c0602f80e100d93bfe20883ac9dfb115c22c864b05ae3bee10c821300653be627d86949def1a2c1dd85d309ce3bd6348874f1de71ecc3d14ef18d16174c1dd85c89ddf099c776c6910e061e143d54eeb8bce3ba627986949dcf192c32181d703b20be2772c68b077613b2771c7951dc31ecc3d84edf81fe067a22ac45308aa00ca76ec68b0a02113427343d78bae0f5a76dcae3096a2b9a76cc29f0bb2099a33dc64f0cf5) (q (ReplayFast.packedGroup 6 0x44862698680a23f192c16b511d8cce152c3c44e5f8cce087c3524ddf9bbe341c1e78d009bbf0f441e98dde9baf375c1728e5ea2370acc1b55119a1ba14c288bc4c921354456770869ca2270eec76e51118bd21a72887c64905ad442603e808105524422698c089077634c2886c4f10986420a373cd75034a33820d6c6910dce06b27a2c4bd08961182083c669027612cc08384871e8a1182885c5bb0d0544262f0827ca20f3eb434e51058f1e1ab430b510385ba4406801836aa1ff110c1f950fd8a0613a287dc07d00fe13d40dd50f9830606da87bc0bf016a110a87ac6ad0f1d427684e845ea1e7080c1134f7f9efe04fa878c6870baa17d43b287b521c943be76e84b50a021d443b08530a1db15fc1d250eb81da1b12874c07b080a1c62873d0e70a4e14b471c50e79d6614ac71b50e58cbe1a72871c6270822110272ec02f21ae11540974cbba1c632ec11d8e5ca1c7093c11a824d19691ec63d88794a1c30f441e78ceaa1bf18547f7c6ad0f391c4e7f783a082df33cc0b78cda8dfb1c4c37e50dd8ec61e9286dc0e901da3372362c0590d8943660298032a1af154c86ac6730c99434e05d86068127024c13e50d181763ea67d48226a19f075c07b815ea19b123420e83b2a157105c8554f95838a3e540a250cb8b8e43261a18255065d431e3ab87bb0eaa1dcc2f685c50c6a1a6a13bc27701ba02822fcc34905860cba286c50d0bf21a6a849c4fb212542ee3da854b0f15403e1b3900f06d50d761ae90baa18b3b8434d50c389aa1a12807d00f0a8d430627a90a8a17f3efc85b50bd889212bc23050b7889242da7adc449095e14147ad8460a17712bc282869f0a6242e63b187baa16f12bc34f84610e8a1eda85ac4f50a8142ce2788694a0cf13c423841378cde419a098c137003604c2858c5ed0d3942be078819ea15b3efc34f436586ca19fc1a186550d3942ae1be83aea153179434a50a78bba18ba852c78f0d5a1862851c377073942862dd8684a13f19242b7509d8e8e1e9284dc66d0d01426615e833489df142c277509788921d0c22f507d8ba241f284ac21505b5424e04d81bea1230e5423b45c98f461db42e4508f82a2423633a84aaa1170aec83f50898cea0be2134ceed04d1421e3c787730b954216323856b0ad2014c1bc839ca10711442395081872a15ba83fc67502a20be283ec5ed0b9141ee3b0852ea0f319d40a884c7094941de2a8803289d7140c275507580ee01ec82c844b20e71d4c3a28460a0e304a423b50398aa240e2837c76d0f4541b625d8461020606fa835c5dd0d2941a6154836aa0cf16ec33f506585520da2831cfc10cf5418615e832ea0bf0aa4316505d80f601d421283d8a0b719ec22f85ab071215a282cc44b09d9415e00d821a8d4b160c3b586a4811707ac7ea808aa0ab013404f5053878e0f2c1bb8f0ea0a31af43914d3f85120a5469f504f80b2120c3cf8f2d028d413601d8059019641240b1904b8da61aea824c1ab0115411e143835b0d9a1c463888346811f03341e9803d011d411627a81bea08700e41d18fef9fde3f3a020c041013d41062f383f4a07f022c7ea81eca07b037c81dc0471e1540e62a78032a06f055c0af8491032540d6067803d07aa023a819c0df00e540c60b08072a05f175c30a502d89f21a521c0c38106fe19327c1c079051a3e0a815c37b073940a620883aea04f107c1d7502585760b5a811c4fb200d3f460718fd0a0430ffc38c501f80c20774063501d83be055a80dc0191e15406630e82b28c4b189434a50178c4e110a80ac4f70d29404e1a882c3066940461a580c6a01f07847fb4f1d83c23c72806c12f026e03cc16b500b8a5a10aa804c36f07413fe62ef86949fdb03bc0af4fe380a60e727dcc1dd00c23ee27edc1ed011a3f5635e86ea9fa710843044fb186ea0eb2368c41d1f610436045810d0da21afa7d8c49b07653ebe1ea808c9f3b14b40f646218c421a527b9c75709cd3d8624181469e27107c28e46df86de0e8a0cbc0ed03861aec36f819686f70dec1bc864c84f309e434a4edb9f5a1a6a76cc7630a5d1ece39a87a485fb011403542f585ea191417e46f98df21c3e38783468d93018c364472180ea1c823d7c6871f5d161603285848f5b014478947ab88063fb23d3c2911fc51e8602e8fb08f3f10147ce479b9db62bba0b1c1c502c501be032806e8f2701947fc4791838a3f523c6c3fd1fb51e163438f728ef71a1c7b045cd8d1217322e4c6890b91172e34485ca8b8f1a242e345c58d121712277c68b09dd13ae34584ea89cf1a2c273419780ee065a047c075011d096603c8258833301dc0cc43a380ba0e8a045c07501150f0603d83c0874301741d043a780ba0e9a1d2c05d0749088602d8220828f01640a3414180b205020a1c0590285051602c8144827f016409f43bf80f60efa046c07501190f5e21283d685a7194c16944638ca2118a230c65108c11a6e343869a89db1a2c27644e98d1613a222fc65108bd1a76343869c8d431a1c350425b80f2096a3bcc3391db11dde3cd878c8ed31e6c3b4474b8f361d2a3b2c7a70f211c063d38700802b1e4c00a46d18f261b4238cc79f1fa51c2638c87088dcf1c6437347638eca1d8a3abc7650ead1d1e3b287468e6b1d9439a47738f0a1dca3b5c7850ed51cce3c287328edb1ecc3b647138e261dea39fc7130e7d) (ReplayFast.packedGroup 6 0x36ac2948d80a06f032c81f4f8383be40da0e6c1cd1f053e9e2048fa69fb7032c7ed512d81a64532827c1d3209d1eae06987aa839f17b48964199839e0662863c5d1218d43b620590ec9f5f033c7d750e381c6438a083c449020d412601d904889df1134277505d8bae41723d0c28f0f411e7e02e879e877f0fec1df516383b6458a8c9c1db033d332e01d8cca903f13ec40f51258ba244923bdc3450ef5058e02c816280df037c037515f8b0e457a663c4c5198d464631c84eca31f1a1c3458854a31b1914197518b85860bda8c4c619052e0daa8c3c6610d35461623886430d0501a60348001001a1c4a8c1c1fb0451460632485a4a2ff192c17d4fc9808a3f228bec2bd066145ee0ae8fed0325181620d8604a2f310840f0851ea2ef013c09a4c91939217645fe4c8b867e0d044ba47d18fa2325c0b28c908ccb13c423941778cca196c3308c5a82e31f440b8817719153f868ba8fe1171545d62f885ed170945ce339854d0b3d45c62d985af171145be46785ad119145b606f82b4a2d70cd41368f349edf3dbc504831d11553dbe18b8323111d036e24a8f6e8083036c02051698c9a0dec8b3c55500653b8e32b8ee30d3522a6454889f060e24121dfc371079e0efa813c58b204d4596101825ea2c7106428f51618106018417982ed040a19341c28032a2bf1904323915d840a089a8adc04d01393e9e03b805d08fe073c7d39008a2ab007c1d64789866e0ae43c4514f89f606fa875c4f708ed4376225845e9fb700ec7ed4535a1ba14d2848c53b0a3514f629e8694a087086c2b7408b8196022a80bcf2d074d3fbe22d864c999706ac065808c802f009400b84f119953f6e0d58fda9f83191c23b4ed980ca018c33885a49ccb3fbc3094e618ce212aa6fcc54d0ad137ae03280610c8e19042554cd18c8a12aa665c4f30739330e2f08694993705ac0e281ee990b332c1e98c8499331c9c7cf8f2b1f4a00240a04c958a9a15aa647c6470c82129a2d3c5bd0a9a15ba2d1c5a70c82168a646c45109ee424263dc6570d35209e17382911f29207e2f3809b07ed20462ea8fc09007072c87547d3826a06223a4c749191e31dc0d28c8c8e931d2463d81a719351d260d581a318f110a621487490f9b1ff418488048e93324c8a7842990061f4c21484d30f8510a621491590cfe19ac64a87fd1bd61d24031823b04a639aa3afc5dd0ad11d26031805f0f9a32ca214c8030fa612b43af80c30182018c02f8df9020616dc2dd87c310362044413881f099a10a42128813217a112433287410e9212141cf8e6519a2326466186b380721acc7e74c999bf2040c3e98803103620443e184cd102639947308c989ccb018c03082f5105e0d0c85b4e618b761f4c40187c3099a33443fe80c3018202dc031824706061fa41b582b30a3608547284c998fa6200c3e184cd193137e6030805f0312200c3e14cc38a3632ca64cc0c30182018c02f85211966330c2b2822f1949200e030806310060d2417a4803861a1ff23e6c06100be326466b82e50f991f4e401806300c21f4c6fc8e6705ca3d9c3fe4c9d8892117a649c66f1939200e032806300c21f4c25188031cc2324c6df480380c20194251823b1006204a6b3c36f2085331e3368cc699a316dc8aa4cc780ca018422884a6992b030c060866d0a41200e032806100be334c64c8481198d1d7e3af806500c6018402f87d30946200c6698c991966331c17284811ece1ffa649c4811025200e3af87d30d0a030c05b80630476093473290171cb51f4e06180c1213614823e4c17119251d7e3e4875e8fa305e40ba816d1acd1b6611086d9028d1f2606180c10a3d1d7e3e8875f018602dc3e4843f202a030c05b84430bbe10fa3e4c06100be1f223e8c75f02c21364336867f018602dc76c8c948f9b15ec40147c99bea05b466847bf8be23b423afc7cd0f7e12b48ad84cd0f921f4c32f852f0ebe3b8434d85f10b761f428adc7bf0f9a030406185210b7615cc06180b700ca018c22186091cca3ae42bf8ed08f9b1efc8ad85b70f99456e3df80c3018202dc031805f099a14842dd844319a208ec7324ed98b76110a3dfc7bf22b21ff48ac80c101861334290806300c23b641a88dd7105e0d144024ed9895a19fc1b38343105e3b6440d4deb80ca018c0308deb05ca398276cc6550f833b647a947bf895a1f243e991590f7e1f041b3834322b51f063df87c90fa612b43e0834522b71dec76cced90f754566337867ea2af0aa410d51558ffa087c40f509f8bca08543f3d09f05ad1ef63f3830d06061ef23f3c7bf06321f9a64ec06300c20aec17d4c9580c2017c8aa8c9502d232728aac17902da36e28a9c5e50ae145462a685a4a29f201418987e8a29b1adc39383a1000e3f3a8a5c2c30661452602380708e5f1c7c39751479e4e0eba43cc5911eed21be43c8871062e21ba8a2c0bb0c153e060e383591f01450e10282248143027477c80a08333138c0cc514180b2074c366513f88ae44f61c2864ca2771dcc3aa513980c6089c01480c6a26f196433d513588a244ce33a864ca25b1744281912d0c7218dc898c5c5225f3df434d512d8a06174486387b2a257195c33d5129868244a2851c56b0ad2014c85151298bb602241edc78f0e660f6a893c67509411ece28184e687af1ecc1eb51258bd6152c2e2512380fa02042f2821504fd))) (q (q (ReplayFast.packedGroup 6 0x78e1e68a7912423ba40f147f594fe0cfc4b041e585fe06a412a83b703ca194c3fa8b5b229a2d6434485d120de1e8c8438be90e9e18e42768195062e0c1c584914b156945365ff906f1809416e26584a08feb079417f81a906361fd27c4c31715e12f9625d8b8294cb05442514a4d8b5a44da3fac65304aa0edc5c987f50d12174483787a9210e258c38387450a9218e431d810b1f111fd66308c3712ba112c0858a4d08c21d043a791d50fe929368cf87f59dd2312a3bac65f0bea17342868773068646fa286c44b0d12152c32f85cd0ee21dd43bb8757056e2f9482c41e585fe06a412a83b7236614340f28a4b14a241bc526450d9242247c837892483cb0edc12a82ff035246cc8a69195079a28ac77481e30ba241bc8d287650f52421c538854d0f2e1d1431a86390976416a0f1ca8114da29943fa86570976140c8ea87570ea21eec3b08c7b0a1a14c429785fb03c607947ec51e38f3216ac89551e185f2477e0eb80f7033d453653f8a7b0ba245327a3c54b1e8d3e261698463041a3e228ebc9230676286a43dc87b08c1452e1a4914a927f106c303493b927e24ea8e4c74505a211824a6c94d039e258a8cccc61186e44be34385c8a0e7475422584bb20e5426e8cc8a509bf3299c0e78a8297cb06541984b2d8b6e15346c14a6396e6140c8ea87570f7647641898b2c929f16dc6fc45c99dea47520d4c69509e60bfc12a83b723b6477c0d486530b92253c53189398ca62f940e791c9067e24e25f2cbd517ee2f9432f85cd0a0644ba4a7d1db04aa194c344909b1af62dfc83e906f0ee21dd43b9833f0eae1ee44a7894720b243942a5865f089606541a18777056e0cc284dc6532136073c837833f1259426e5ba91d50eaa1dcc2e68b868b932e5449b85d10ca60cfc7f085c894ef152c84341a984aa06a48eb8a2714ee073c5124a7794ca426c53941a98d122a04534892514e2294453b85d1089619442f591250b5e46943b887750ede1d143ab877f09da139c30981a90a4e11828efcb9116b247765be8b730a0647543ab87bb171a47645c251db8b6e3d2a8ecc65f0be21a6a8ebca45233329340e78a46a137475489d85cca07f47545b94e1981c60ad26c1c66b0b3d2cce59985f116591e6e84d84cd0f35256e4ad810b17f92a1e1898303150d25062f685f5170d041e502889714aa24745238a5f14e2142c083493f927225040e7893e94c72fbc531893a9af717b42fa8c4297ab17b42fa8bf69627140c2828bd494c70cfc8e4487b8216042443d4949897a46623cdc383005e19b4255913f0586055a17fcf2f04aa0edc1e6860d064e298c06283f90866106c34a84f307ce0f8c316862904da16ac2dd82ff0ade16d432386490c82457c8d584d7164a1e6c877903f12922c468cd8b5d096a2d424a4cb1103ce24d489587970ea21dbc2e689491dba2512588ce4d1c3234ac7228e4b0bf6016c06785091fb11e6e3cd8b1316522cac58c8b111af62c8a589caf115de44ac3cb87510ede173458d8edd16252c961898b25166a2c1c59b8f4916390bfe2d591b7142615bc2da86470c9219048af91ab14420bfc5134d7b8a1635ea17fcd830f0a0d0c1a28331033e03dc17f89fea35746ac25584a1033e137c198815106a1475622587b2942728445068a13143628747a4c44b0f6612ec7a4912aa3a7116432651ab895612840a584dea1df0c5c5c0503f862e2e5a758c2cb0662467407b84ab10e1295e1908a6e8f0b465c6c18a2f0cae19ec3c287970bea1d4452b8edd14c1360e534892514ba474c5414d7b8bea3b8a6bcc45902a64232531c3cb070a0ddc46b83cb06ee0e142b4856f04e229641ef903e94b318841fb4a4386022aca47ac645066123765318a6b14f643bc52c48d981b23f622c4c3cb06ee0e142c488d784da15ba22ec18b08ba38d46c1887290eb062475887d110ea237446b91d311b121be0c4886f23561f4418b88f490df062471a8d7910dd21c60c484dd0f361f4445688711af622ca2c4c3cb06ee0e141c1858907be18842b44589865a18b42c4862e923324645238a4f1486474e0f390eea39f06245068a131c6a2232193c2a9239e0f2c1c183850d2a0f7c316862f20ca0c9c2c4c64d0b12182a8e8c3e70d29473e21991cd883618b28bdd17b0321472e15c911ca36b46d42e651c98ba241bc2e485eb17f52c26586906f161117362a585f50b9916fe2df869aa38f07f42b751c5a25619ec32d8a5ca2eb45d45c651c38bda1e128e0ca7d0d3e29628dfc7b90d3946f60c48a711c6a227a8ddc18914de38d444e51b98732085c2b751b7942e0c8453d506f8d0e41ba8dac7770ee146ce3278651149d46c62f890e4a35f0c5c59251ad860e2b228d5c171118d3e5602c8f9490ef04240858876a35309b41b150878d12421a8d3c4ad0d0546962e8878f0ee641f48928a76a3471a1c3b287972255468625d8934a33f12ec5c7506fa0fa17448374d85922e0cec5044d7b821636126bcc10b03ce35e41ab8d7a9b07042c0f38d82a33b03c409a519b897612bc5b55199895e230a81fc62d0c5e16d43054eb182e2237425a88d69c6b12f43e84d859b0636a42958dae835b194419f810b035911762568e350a4e14b4873845d1b0938d681f8eb10a5238d22e4c6890b91465e25d8a2ea32b1a1c3448a7ca29b2a0c53f8a7b0d0e41bc83e503f88ba) (ReplayFast.packedGroup 6 0x106c06286511e5e0edc4ac83c70836103c09887df23ad04c61e383c908ba106c3448f2f076e1e8c098876d12f904c61e4802f00620f1c20d840f018a0edc1ee825502621f7c1f08a7492ef065415b833492e3068451d8a7701260edc4bb834112e125de51d8a770342024c4bb86890ca23cbc1db87a30eda11741e5841b0fb628c43c28a2892ef0edc2ea897192ee117434a83cb09e60f7c20d8a5912e218a43a984bb23c529de1e383c9081e106c531d05f08b929664b791d512e10f760cf83dc9477068451d80930fab11743ea83ca94770edc79781a1078e031420d83c9005e25640cf8d8507920ddc1c283c70836031434486511e5e0edc3d1876d12fa1f6c2b78a3b06a20ccc12a8131145128ee161916b071525f652087850fb628ea4acc19f0ca2174c5208a370fb628ec3ba825507bb0f741994957858617e41a4866f22ca0bda4aac01d044924e6282869a923319bc17b48dd8ae215ac1cc907690ff0c1c55748778ede1e123f6c6870baa1e3c3f685ab0b6a468c4ab48758c923cd2438c2c310df19cc17d486b899a19b434148698cda442a432c651213921863b6878490bb0d0c3d748578bf20d244224855863221fa426cf4106d5212e21b8628908b45948c54843884617a431447ef8d1226c44e385d30fdd210602580a4907f0c1c550483d860e25f2410c95912aa12ec89b47fb8c8a19fa3f9c30715b11fc61c1913c8fdf1e3c3f6c7730f091f7e2dd86288fb716d41e185a322e63de23ecc30712f51f5e18b899a88bb00c400f845c8fab02ec157838a8f0b152c2fa85c48e3f17542e9896a8d6716ac88886288b730d0419d89668b130cdc19e898c8a1b0ae41694269811209a222ec38506ee410a1f3c04b013d0cb6893832d09420d448c643e18a9a16d42b58569042e0ddc79383c4878715342da856a8717103c8e641e78b72360a098c5d314ed041e16190d6820b141488c40a78836182a049c0a7076e3cbc055869509e60f9c1ef83e304fa09fc10b81e70126031409881dd079600bc1c18385026a0cb42b485ab0b6a16ec0834093814e02ac34a84f307be0f8c1f3827d04fe085c0f38211004a020c1db809308ba0f0c31480330b760b2c8018335233a03dc1f084d7020a21c41c5887516a9041608291cf064246ea0f3cf2f076e0cbc199864b0c920b0c165919d0ad2067c2d585b50b76075c1968107a006041c1898870820f062426b810503ce284c8de81070f0a38d41a2888a88bb020c20d809287c33cbc6bc835087bb067c809432d865a07640ee8cd106690cb619783330c8a075c2554279955a0d145f441a996423b7458b413185860d3c1974105948a246450640ab855209ec13e83e704f1024e1558093018d029e77c8ee903520edc1e680ab07ba0f7c20783e1079600bc00f8385026a15bc2b48f9914b2162409880a7001a01dc03a8d1319ba31e43598109020a1f52098c3df07ba0f8420783cb070a15a452c88dd088502ae79781a900ee01d41db81310a1a16248e8893f1a3a0cb43ed8695015617b4422886b17ca1172196c07500ee347468a8b2d065914360988f2f035218340558694865b01dc03a832d1041117642a87df021641d2196d0f30afe3442098cf2f04ba06a41db832b20f623748ce81310d2a0f9c1f1893f0b121f5c28687db0fb21c7c195832d04aa1174410854d0ade09b47cb864d0ce219cc26b90cf10de21c23ecc38301fe3c9c1e5450d84aa2cb441087d908ba14323ecc85710ca217453188408faf0edc0d4813106561a542c4893f07c60f9c12a87d70fb61c7c1958255076e1174410854d235215ba22ec653231e01dc03a845c8faf1624329918f00ee01d48ed88210fda143422ec45d0ba217ac0d68d650fb21f5c28187de8fdb21948ee88408e3f210c41f883d039e21122c4c7ef0fe61fc43fb81cf0ff5143641f893910891176434850d109904c683d919d11ba0cac1968f2f035209541db83270d2a0f8c2c480c50836067c76f862d0c5203dc13685b50b7615bc78588210c8246ac26b81311d620e2c43a883e8717135c22e90ee82631fbc8d981e70fda1dd43fd40ab814e003400080ab00ee01d41e683e707c6345468b8d1b1a2610b439d8f9f0d6a1c7c1d0838b08fe120c68c8cfb109604c466e8d0d0a5621dc3f8484b814e000403b807502c206147e78c788fb7215c42588650fb62104430810b20e5237605c88dca34b103c221519181061154238847306ee453608b803283cf079c50b509b8a16139a843c3cb081e0fda48fc5ed0a163b8a46ec19f017600bc1e541e794d6247c0f388dca0f7006c00f819f018a0f2a838c4f7072e41c2251c66d1ec63cbc7b384a10946115c22c83cb018a055a836c31316692c263a8907a94f31eec8ec496186262ce249ec325113d24ee18e8317117918c618b8b20804b0094318492188ae00ca0d4cef903511fd653f8df914dd18ce33183450d3918c606183ca85ff112c27d91d50ea61d1483642098cda12820fec6890a96197c8da41e583ca18c431985cb227613b20f2c7a3210e1d3c8c841e3841207f42b541a9876e0bfc0d481e503c63ba43fa833f127624f23faca452136292a0f1c1e30fea0c6c490494d889612ec8ea91c90ea524865158ee9146228940e78a268feb1fd419f895d129a3ba44a947f594f637e47748a6e83c71fd40f1833f1265)) (q (ReplayFast.packedGroup 6 0x2df42f18f2f0ca6028461a8c3713b630e44a785d9067a1a1c61787a30cbe17c4770869b0a0a3024383c4510411028627b80a108ee040c5c689a90bb20cf43458f2f0ca60edc3d1874f1dba1c1c6308209183d1c1e34586530f461d3c3d487070bc60edc3d9863d05a608344929080814313dc2f1864708a615bc1e580bb081e0fdc02580a0948b11343458c4d0f4a142c7b94a438d161e943ab8edd0f66307a408c8111639249627b839508ee178c01286490aa20e1448e83cb01e203142078925033d28de19b833d132928ce08f847894272b2418288f2931b0cfc19e890e928f12d45b3490d959e140455d45c9867a2642104c4c50411117628288768127024c22e85c90bc240b22e4c90d078e106c207845d0b9203141e4802f07ba17841bb8385128d25f6281877492db211419749638a061dea4aec337067a26624acc6730aaa19324a9c04901ba02724a3c56f04da18b222ec90d08ba0f22492c4f7010641c4019837707ee248e0d78476923b097c19a491b858644d248ac64f20c5244e1a18332921b024c2ef9014920f083c4f547718bba15342da85688b9b19c432643e598a61e1462240ab8ee21da42c14093812602ac48385df07ca24342e68bfe921b02ac049831b1495236e25684c1096a236c5328bda87cb0f94483c3c9120e11762ee845c920f024c05583c9070a0e0c1e3841b081e292c2f0905f160e0c5c5ff8327148502ae05589070bbe17341f2890781560f1c207841b07c11f7e2fa87851efa43921f0c5dd0fbd0c9e161866f0c9902ae04983b707c2177434a8327015613cc486891306362f9c60289cd17e2241c5fc42ff85fe097a489ca4514a225b45238a49120f175448343278bba29da055c5df064e02aa488cab515622ab455789078a0621da2e4c5e120bd0f8604983b70bba17241f08b01161a2c0c281890718f224344c68b050baa21da483c5dd1e5e0edc1e38af30836174c3ed887716090f862e48093120e0f842ee83b7121a0c5c5f38c0517e22fe42818c7910ee17544e6490d8bba3cbc2a685b50fb615a420d839107950f862ee8f2f076e0f1c1e4841b08ba1f6c1f0831717ce30145f88ba117f2140c484c5d310ed241e48385c98bba0f842e44907812629145238f2f076e294428185dd121231e422e896d0796175420d89069213177479783b7078e28cc20d85d3120f1f6c52488778f0a3df43ba481186022b023eac4f50fa91fb62248c0c8fab067c19a45c98bba1f522dcc5b9120e0ce448a4433866e0cfc19e8908812313ec04843e58bbe31e2049c5dd01250cb6343865113762ee45d7833d0b9104c655591cb178d024e09880930b9904c63f6832d02620edc408845d07960f24219841b1df218a44a8894b12be25742d58f4885ff15448e342cf8cae112c3438651076e47547a4907305fe1d4c2d582cf07ca1ddc2a4856890c3195c8ea850309763d243ab87510b561eec3b088438d36210c29748218d0e19445f289f5067a4662408c32d076e31e41e3840f083618a482f85ab164a46da196c32d1042173622e83cb079210cc40842b788961a24328854b0bea197c3c285cd0ee21ed43bb82b70d39208619680938d2a024c1e3840f1023106c3ef409389f6024a196c32d0fdb0f8422e8ee907910f862df869509ea13cc1f083c68b7f103c4be432d8262194479783b7065a11741e583c90866106c3ed86950c5213ec2d58811104216fc4888953067a46843f645bf90c216fc49748618ca2251c48684bb067a1fb2410c91b12463d2448e48118d121944489892512c6208419e88108b9b152c22586890ca21d443b7878b20b225642e6438b8f761dd2196c32d05520e2c63c83c6865b1a243288f2f076e3344509832d10ee2ca419b8c79078e2ef420d85d30fb61e8c4308c4490ef194479783b718f20f1c20d87db16ee112c8ea85030eae1eec3ba8b2f178a0cdc77b47758bea197c34d432d946e194479783b718f20f1c1e4841b07060e143ed90a30b56296452b85d310ee12b42588b7b16c61dd412a832c90ef44ac18b879710ee2c8a52bc31715ed28de79783b7097616fc63c83c70792106c1c287db214616ac89587970ede28dc2e983170f0a2c6a51bc31715e9284e6688f2f076e31e41e383c908360e143ed90a30b56284c5178a5709763d248958a3714c21e5c2e9887699a328c47c48b969917112c4324c799df2024a31fc30712fd16fe22586570d1219448ea850320e62f943ab82cf0f7616fc31f4987860e261a5f2c65123aa253477a48d78ca2475428187570f76235c3d24a6386262c7a52cc31716310ade1a182b7065d235e1aa8f6a826304c446b845d07960f24219841b0fbe28ac18d8b8e947700c412f497d886e0f1a4bbc9db20e6279246bc1a10126235a4acc25512ed0f7e4c389d502762222098c131067e1a240d086511e5e0edc4ac80930636117434a83cb07be106c3ed87df172e26b42ea87a30eda1e145c44971832a0cca4acc3c908ba068446bc3c7081e0f8620d905f079200bc06283dd06ee0e1446b838a826325c409881a101260f8434a8c8b07be0f8c3ef894f014d0f864b881310342024c4ac86890ca23cbc1db87a30eda117434a83cb07be106c3ef83e092b317544ba845d0b761a541e583df083618a21f0c7db15061e1453a4131878e0f24207841b14c606841e383c9005e) (ReplayFast.packedGroup 6 0x3b8a251cac3060e30ea0d4c5d5067a3cbc3448653076e06a43838a47068624fc596878f0f461dcc770874f094618f631e912518663b7460d463d987a3b7461044a38fbe1a7c1678c1883530d8416185d5067a13e43448653076e1a542f183c900620e0c1c2825f020e193448d832f0caa0d0c3c787a30ee61d3c25181a9062e318c8928c5a89471f7c3d785031fe105ce797808701260edc0b98361094626044eb89e713d60c1c4f487070afb274c276c44d0a16431c27344a38126021c0b983611e5e1a2432983b7067a17543c787a30ee63b843a784ed0e0e476c2518c51224a311a251c785094635ec6128c110cc6142c34d44ed89da1a2432987a30e9e3b843c78773076e0c0c251cacb09462af2276cc53060e2b3a1f2cf2504350d862fc836114760f221f1c64712490d861ca85e305fe17e20b9c02509f21a2432983b702e626444f389eb066e174480383c90062007c1c1838523221e3c3d183e5098a1dcc770874f064e0d820b9c6890ca60edc19e85d50f1e1e8c3b98ee10e9e0f8c0b98b191656128e2f6907d059e171412a83430c720ccc0ca84ec82e70edc344833d0ca617543c7877307c61e8c3a78ee11e5e13e40b983e50e0e128c4838361a0fa0b3c12a834312e20d82251c3b7224a291c1a182cf127e2cb462343e586020f920b9c3b707c60cf434486530baa1e8c3a78f2f09f20c041f2870702e62af45678ab9084f113484d41738d120cf432985d50f1e1c0c3bc82550f461d3c77086910e121dcc1db82c302e6291c19a82d30686065431e82cf09da30b21f2c6890ca61e3c3b983b70d2a178c1e48383062e0f940838acc87c70cf434486530baa1e8c3a7878f0ee630a46288b270f0a310c2a683e306022b2a1f1c2c30ce6246c3268c15088e426a1b0c345157a13bc55c432d89a628ca0b9c66f05860cf44b6829f0baa3cbc1db8343127e2cb40b983610e2e1c543b78ee1224a311c167c5ed0b8a18d434e417382060a7c2ea84f9037206fc0ca808504d61bfc3a7876d224a3094623817309de23c47aa8c10835b0d242fc86751089042e343868b1871021e04383770792021c2f183e30d2902863458c8a813b0a7c30b408781260b3c4c68087076e3cbc05083c70792113c05d80c5081e106c017801f013a067c09a810b104206b452b914b065a300461c84a318c106b622783b70cf21fcc525410b889e26343298bed184e31244f28c4d12a22ee4345844b021602243d48ceb035a33c467a8cf919da1d1421385f31f4e1182050c3b70bc615f40508c9114921ddc5c685d913b627d428191d5129e1d5c53c89ec8eef32443bb85d9121e042c4bb477792b641cc61a40a18bc615f4797898d0ca60edc41080a10eee1e6c8cc8957094630e44a58ac10d0e042c3d48745217a0c146048f6311d1128e32983b70d16112c3d487a314861d143a784a31ec64754256887a8f3730045ff8a51129e180a3bbc98d0ca61ddc8cc894f129a257c59b8c3902161a2c22583010f52290c56c874508c23d142568a6511fd1dde6008bff129e2532050cf2f131a0edc050838310ae0f2c0628ede8afb263432983b717da309c62489e512a21a2c22585d9021629143d487a318261d143a7846120b212b40ca885f0946312a167c093010e194c1db8f2f11e60b3c81183c70792113c062840f083600c412f8a570bf220841968c01187227dc630844b067a1e6a196c6530d0e2944196842514b20cf44ed89f51306112c28191d5165a0ae43318eb91da21d4c4f6857d0eed296634387a30e9e40fa528c6870ca62724528833d1f59208632989f3067a208252bcf2f0ca60edc51b882114ae300461c8c6108961e6e3cd8a4294af28dc32986870f463b845289199165a2532528cbff165a236a524cc5f0bb227da523c2c30cde25b24a6ca370ca61a1c3d18ee10e9e40fc46dcbe3039a2fd2410cbfd186a44bc62f42cf8126021c4798a4914a21fcc27d8a47059d1fce1db83c9089e00c412f85f90fe619e41838ab310422b02167c3b711b63cbc2f180a1192217644ed82cf13ed236e19e89c913b625344fb40a18ca60c1c18e88db0142300461c8ad911fe112c8478a4291b712ec46d8ab28143194c2f180a123452946049808711e619e41db8a5109f6113c5254a518126021c4798679076e1a542e78a4b862e2c1c58e8821166d29261db8bfd186a317c3458be50b9e0b3c2274a478706401c1e448f39e5e194c1db8bed184e31244f2868b08960cf42ec8a450f521e8c60987450e9e41640ca8857148e312c33684a1095a1334230810911e5291e1db8c27067a194c2ec868b0f461d3c82c819510bf46bc8a591ac90af191c32583831e6a0f242f1856e8f7f00cc16491688e6b19cc42b444f889e2f242ed89f284130d241b340a18b5616b42b4854d1709021e049831b010e0e541bb83c8810f3cbc1db8b7d01420f1c1e483f9081e106c01883830ca6021c61a8c3713b630e42278b2d04120cf43438c2f18121e8c32f85f10a0a4312043c25f0ca6291c2278087067a26ec4fa89f723b6109428187bf13d9113e2eb85d91375021e34587a31dc21d3c76e8087165a082460b8c1f039b140c8ec40878d161e9439a87a30e9e27d442f8bcb18c2109428187b309d60f6473f8637089e021c04481cd0f5d291e3298bc913e6317419e85db0412290c2268c1c8143)))) (q (q (q (ReplayFast.packedGroup 6 0xf261e487be87b70e5432983db067a26ac0e783bb13390f6e28186870f1e1e8c27587731dc21d3c1dd8635072a2d2a1dcc31b06ca0f7c043817316e60e5421e83890d0e194c27c81a10a061ecc3d187a51dc21d3c3b1881510420f6c2998ec50a5e01d404280cb077206ec0df8195023e13a431b87af0d360a540be87cf1f0120862128b8c902b0e545a442a196860a84284c33d13450a8634386530f463b841508c7b0a0f17b45ba42a18a0a208428285090a0e1a1c32987a31dc21e3c35687330cae0c1c18e88310bda109482e86170d3a268c40a85350542411a418c8eb1eaa302a3c5ce6522550ef628186570d0e194c0d084eb0f461e943d7807b07760ef477087630f1631ec2978531063a17b42fd80d7106a3e02384c1a10e122dcc18b86570d0e194c28189a9067a1e8c3d287af22323b843b18307063a071c63d852f052a035c1a381eb0e161ba2410c4c1118a3d545b047d78a9617d486590e48f1712d42608b411eaa22fa384c4c1128e3d5446543658a1a0d92348c691186a17544ee46918ba217644ed450d89f2173c34a4445888a174c2ea89be888b27d42ed8bca86cb0c6c1ef84f90f160d9419b833d13b6263c4ef89570d2a0e14835897f0bc627444ee8663136a14142f6869b084a1eec22287630b5614bc256918486cb1e2c18d868707be194c27c817320461f5c41085ed035a14143308eda835b13e432988210bda1a1c0d68385174a2744212878f0f461ab477086130c2e16ac14b829f06ca2c3a0d6c65309f2277c428884f176630343c78691084a114435687090c2e11dc309829f020604a42d58b1f0afa15b40d6820d0a1a2b12410c687186e2ebc1c287a30f4a10946048ee10ec614148ec852f185e12b43f9c5b71e291f5e343865309f230d461d83850f46302c77085050eea476c618478b86361a1c1ef80870ca613e42818173035e0cdc19e87b30fae26ac2f681cf077626fc4c5838512ae26cc4bd8661089a0ae434d87b50f6e1e2c3a5854b1e7e26e4441866b22411f5e27c90068f670cf44f989f50d2a178c4dd842523b6180c4f685f1087a3b420d7c1730a061a1c329878f0f461e943b98ee10e9e1d8c0d787b309d61dd41dd87d70c6b17b434d86a10c6a18dc1a185c709d209544b847d7979e476c5e147b38d0e194c3d287630f461d3c77087a90e96140c27c87b323b21f5c21285330a5e12b40be847108f2190c08f88fd11f21f7e2db86828faf2f2c8ed8bc08f67140c27c8c5d070a30742268fc50d3e06541a18a4706622b5c3258f3f08e2134c47d41af89f2178c79e83f5084614bc256847108f2191c32581af1e6a42023cdc5f108891de64ed85db175d1dde4ca85db15f51c5e2828b0e8e2b0eec43b46218bba13e479e83f50c4215a42b886470c92248c79a43df87be31344f585d5067a1a24616865309f20c6c629906b18a2408c5df878f07761dcc89291db188d0f7e1ef8b6e8e0f3efc34e470386022af22d6c349231515f627c86470aa2153c8a6847687bf0f7c2b0c33d13490f7e2be839516fa0c6c0b983df0d0e194c27c85610bda1e3c3d187731dc21d3c2a48bbd106220cc2d686ff87360e4c27c84510e0e131484181170c7619b431ec0330592193231dc5510a9a451a2b0c39507be1a1c3298bbb189e0eec34a878f0ac21dcc3c28f4b188515f65be831b02e613e48118427067a279c4f489b7070a0eec2be442787be1a1c32984f9084e17b43c787a30ee63b843a78549177a0e142d6cba70a16461a2a4c5ed07763bc416785c504aa0d0c31c8333032a3b9222ecaf70c662a8a213c6871776313c1dd83850f4630543a7842687cb15a443a857083cb452c2fc819504aa07921f1c687077641bc3c787a304aa1dcc770832f06860b3a1efc5d10baa279a1e4c2cb0c990e1622884c508e10d862f885ad0c25098e2d285a10353107c1d6417389f241aa043c083010e10648b1851f03c23d0a043c2cd010e024c1db84f91e5e00940b981a904c61c1c81183c707920314207841b0062007c1c1838506ee2cb48c88477064e134c7f6836113f627844ea83df138214042128df486c30b4c4ee89d113b2174422e42d38a06073c4de890913dd098e0d4826313fa0b4c1b0898685a71f5c4fe4263835205cc043809304c6277c80083610c7d098e27c83b7039e27e41318361060e2612131c1cf0ca6265c34a83370b9e13aa0d4c1731e5e021c344865301260edc19e85d50352098c3839023078e106c59682d30f1e1e8c3b9874f0c790b4e34484eb0f1e1e8c3b98ee10f0a30c455f8c070bda198c49c42638126021c0b981a90baa0cf43448653076e098c3c786910f461dcc384874f05a63b742a442d39e5e13e404983b70b96449416983c707920314017838306ee11dc08f815707c60c1445443e39576398456a42d38bc60e541f1856f041a0f9415c82d3060e040c6468c2287cb2aec56a84510ce241c41f245cb95b6318c61083111eaa240a2a4cc3f09470c1c56342638baa0cf427c86890ca60edc3c786910ee61ab438484eb094617b483786ff0b8a0f242a4863b07060ddc23b810305a60834131856d0b561852275c6890f461d3c3c787730a0613ac3d981950c7218dc2e587af04aa244a37fc6ff1eaa1c0c562831d11491bfe1f185e3072a15a42d585ed0dfe1c0e1838b768dff2b1455b8505096a) (ReplayFast.packedGroup 6 0x15f651784b514450e164b5833914150da64b483391411012e025832d857a04ac16c404b8096408c19684f9070a41ac04284ed06d2131644784b7144507960f28a690a0229721b4c04b204613e48358085070a13b4094ca2b025228b20f2c5050a06294a094ca1f14460794512404b810a13e402584511eaa11dc0958173204618d409482779456289c13b8a31143e1434512427784ee226a094c451058619d448d81af025201fc48e412989f2114423b8129022e15442a7857d1e4e03040dfc51f1bd5012e27c804b023e18c40df42778622281a0dfc04b023e13e431080850096047c0958173204618d41b481bf098a06542d58331068609da276ca5f14aa28e45358a7114da0eec27646318c9618822e4c3bb09d5131632381bf0ada065479a436986d2225c25c8a5484ef18d42e491c50f2e1e543a88ee1238209dc8e18a691482444c52e427794b61a7c54041bf8096111c04281730256047c81181bf0e660da413b84c5238a16cc192889a898b06fc7df870886d3130425a889284ef0214811804b025605cc22381bf232a1ccc32783db098a1e5c08f864b0c8e045c31891c50ada18f479a819b02b23f2c43885b3061e281a0dfca5f14aa28e45358a7114da06fc1dd850b218d06fe52f8a391dca29aa025c4f908f2137427c84770c96191c2238479095a408c0b980851eae065434a86371e9e06fc51383690ada012c13b836a86d31ccc2d591c50e120d0c1b480dd05651c263ca8ee10f2e1d448e0870914a61a7c53447099f8a3b9451a463789f205cc81184771eae065423c84ad010a18dc7a887090e6729fc53d8a67147e0eec6fc4709a32a111c1ed864f098a1e5c8e286ff8b6628b231ec5b30b6229ca31bcf51144d18d653d8a67147e0eec3fa4631a32a16ac32784c50f2e44ac1908a1c8c43137423845c994be29545358a7114de247c53645358bb628f2262c7510eca131419c8a1714163b9450844c592e625ac772896e8947130425a88c2891f109c019819d1239113e46384b916c5109e16482cb006506f603f807d03790f7e2a8820a87930c6418188a083cb10940f243bd8d161a2461b41e587760792182d08707e90a8619b85c8835b1a2455e8aa30f461d3c77240878bda31ea042c087060a0f7c0d683d905420ef40428b96877b0c140d682a10a323d5447b831d18a50a8628c84f9084e0e120d6c087060a0f7c28c81ad084e113c247817307b60a845a68b770ca60eec27581cf067a27e2150c39b0726114415083bd067a26741dd81cf05a61f843f1854d0ce20f22247c17307b61c245c7444f860a06b4213831b1701109e1cd83930a32114427f84f91e4210a42628473022e06bc0198f27017a147a0d7c2c90aa219320d6c087060a0f7c28c845108f613e41c28471091a123c227842702e60f6c0d782a113be30ec19e81ac835f0f6c25181af067a26fc4fc850d8776073a251c4f908ee04a408b83bd067a26741dd81cf05a61f843f1854d070e18f2213c44f09f20c1428c8385010e0f7c5b781730636109c19e89e8889f0c1428c84f9070a021c1ef8b7d02e60f6c3848c3713ea0cf40d743df872a3cf43108f0686cb134c3424305810e0d9418283d707b20e5431043d987b2174c2ea89c087b327dc2ed8bcc87af29242ea85d113f50c161b283df010a0c145bc865317220f643458395071213e45cb906b07ae14042268ef7169d0f6619e89ae87af0f5c1ca883b10721bfc5d44305810a13e481183d9176a30fc1c2906b181e30f4212832d11de12dc61c86890ca6278419e853503d22c844ab8305158d0cb627c832c87b3194c27c83d9095a11c423c8451023e113c251833d13aa12dc44444a3895a11c4228844716da140425b8ef711a9113e60f84b711fd0f6627c817307b20cf44fb89fd13f627041c28425077607944ea43d982e61a2c32984f90f1e1e943b9876307b2113c28684a3077618c41c28c21224a476c60d463198c6308c8928f5518b6241439a830515b9143634587a30e9e1ea43a584f90a023b742268fc5077606548a581b91556047c79f88d4889f1a2c329878f0ee613e422784a3077614341c28b1713aa308414f8425224a429460d85cb8b563d2a286cc63167a308c2128f550a6a07a448244a397a60e145d4444f8d161e8c3a784f90a023b747e291190776065457f81b903d2047c46a43d998c2317c5e68385084a307c280852e810b021c5c88085072a0f640b9843d089e0cf44fd89e1138210941dd8ec308da0b446d3444f96f2194c344839507123e2431a863707af0eec1eb8b9487b312d426088d11eaa2db2042cb910a1a05cc8118085067a27ec4f089c1084a0eec0f289d51eaa0c7444441e58a022c2476e40858a1a1a2432987a90f32021461e8a4d186618c439a84a2810b1a2422786350c6e0eec0f286530f1e1ccc33c82cd09f2172c21283d9010a06fc08f831d115118de5d48f55063a235231ac6890ca61e8c3a785011f8a113477b8195060e452c555444f89f2113c23b844708a218d418b8b168c6b194c28083171dee2bfa286c4f9095a12d4260847108f2114408f88e48a0f0cdc19e899a889f047c49d43658a1a0d921edc44f0ba617542e889bc877301647cd436586ca0f7c329831b077205cc1ed85090d0e1e8c77086350a0a1984283869a8c6b2d845bb881710321bfa299c42516e9)) (q (ReplayFast.packedGroup 6 0x1a720e6cac115ae0734568427785860cd448e832722ca00b401882fb04ee054422d41fd82161e943ab81ad972219645b9419b837a0a844ab819b06062b3a0cdc1bd03360a841f290230c7a255c02585610b8206b419e89b7138a260415c89d70ca60eec0fe8f4b13c506b60de819b0542408c1f285610b821a1c31e89570ca61d943d287a30f6a1d5c3b6845d0bda06b42a486870ca61d943da8abd0cc61a7433f834311e906b602581bd03360a8481183e50ac2170422e85ed0d0e194c31e87650f6a255c5cd8aa30cc61f8434e834306662eac12a81ad09c641ba22ec6870ca606f4811863d0f461db40cd83e50ac217047a5845c8b831a1c31e865313ca312419e87650f6a19fc322866b066231041a191b08ac315840de85b70b561a1c0cd83e5204618f432987650f461dfc3b68b7d1af6117430a829d1349117631e85c085432e0c811863d0542066c32981bd0d0e2df41f286350eca1e943d187b50eae1db431e804b0d1617b4381845d0a921f8a381c31505861a5e79a891d0e6a15b2345c3e516fd18d6343863d037a16ac2db87650f4a1e8c3bf87b50eae1db431a46398536185231acd7b0b82185414e89b70a92275a2e0cc291776310c1dd878487cb17742dd87fb0e650306060835105910f0e2f8861483cf13ec2f183e5073205cc31a419b8ca606f4025819503361a2c2e08957204618f438183c303ce0cf44db89eb13ae26041dd82b903fa476c4f141e7832a194c3b287a50f6a1d5c34b81ad157a198c0f38c290bda1c1a0f3c07f0e0e16ec2ee85e90bea0f843158c250a9a1e4c0f341ad8ca61e943ab87a90e8a112c77281ad09d20ae4285911d174e2edc3368f630b6e469c31c43c38ca6271419e87650f4a1e8c3da87570eda0f0a381c68b0ca62fb461389e5189a112c19e87a50eae13a42858c131ec6284a2e0c68b032a194c0de804b0542408c31e87650f4a1e8c3da87570eda2df41e186970b822dbc33782c30ca6112c77289b709ca3eac5db4697977e1e6461645c1854217043818b188b83194c3d287570eca1ed422590591dca13a40d68af708ba1a5c2e0463988963b94230810911a50f0e5ef8b9b17e63b941dd85490c7211343c28bef0b8a2f5c5f585dd0bd215340f3877107860ea47f147e3963218cc55e45c18b821e22167c77f0efa1dbc770907d21920b3a3f0c5ed0cc61a6a3bcc77906691e763ce876b0b05078e0f185f88fb3263c2728b1a8f9f26d42728bac856f15342b641fd88960adc12a81fc8c7f17741e144e5a1e217d42a590ca870b17742b841bd870a28bc1c29023037a139431f87cf061e280a3e7c7bf146228ac1dd81cf145a177443047bf861e280231fc3850fc51886029821a89cb28141878a6e870b06f4811804b070a1efc272833d135a0cf4085863f067a18844d7833d0d1e2f941dd89a88c430cf43ec44e582161f3c22284e506062b12272c6530f463b843d287570fc213945cb8621171d13963298bcb17a62aa427586630a060ae427285c10d351f3e3e783070fd71fac2ed85d313051fae55385d512f51f3e085830715260c1c5468a9f15320eec5f247bf97020c1c54a4385870a1efc556830717cd1efe38f87bf067a20f44e647bf8ca61f3c5ff87bf17411f3e329883f060e2acc2e48ab48e3f1c7c2ed85d313911c7e5cf85d513610e1643f8bf0837b012c3e781bd20461f8c1c28a268c430eec8ea4385a3661c7c104862107091c7e29a919505861e943a38757144a14d422587eb014211840dcc1950712040c18a8f350ade1a4c0dc45358e3e14d44b947eb8cb2416452083bb14f91f8e0258a208f9f408c18d820900961f3c1de84450ca60b0c4ae87a50f461d1c3ab8ee10eda2e043f587e3123a0074018839d05fe1a4c2ee8b77089606e40818461233e2e5c5a6854917251f8e1de87a50eae1f8a3f5c4450ca60ef43d2875705860cd43f1c19516ee1f8632c905917a60eec63047cf888a194c5f38bf117fe27345d0833d0f7f0eec2758c048f6727044f0879988963b923bcc2ff04be1cd600e80310739078e0f1825e8d171a2c3448c268e670c5479a856a8e13153486a410b8d12042a32ec7790ba617544da4659889643f231ec63d0ba617544db463d9772176c4f246378b622d5a247c5510a9e123a31ac3150bc615a42b583911e6e123a2bec3910add156e4ae8a1b067225d225ec4bd119d13b625d84bf118d0c1664885d10baa272a04bc4fb0bc6007c04b8399060912f625e8b80898b2ff446d8c00837f06740cd807f0aa2153c79381bf091d0c56324855112390b2619883330592097a13bc133037106f65139197144106be7b78a2f119e0c54577417182e21f420b9c07d010602d405f90fe82532c440944165805a116c0d7412996aa2e042588b62823f0eb42d140c380fe00a448e4025816e0092042c6570cba196456a40258186009422183ec80970cb4025812907260e6c042811f08a2331c33681af0fd6123a08fc04b072a13e4094906b087a0e6c1c980850a3213b451681e50c6210a408f84c51d96119423681bd1b56123c0168551035e0c9c335815b0c0637d40b28ed11f1628aa08fc4f9023e134c2398643224104a6196808500960e540b9863502523d5427c86950ab6246c13b412989da15f40944631884a287a310ca2f146225a45158a09144a193c2ed83390b91) (ReplayFast.packedGroup 6 0x19b426c402581420cf44d480a1012e012c16681bd004a066c19e868f0182273c4e18503077621dc7a589c681830cf428483bb0896079c4d789ab0bba475419e87530eae1d443a287bb0ec203044d084af0359030619e866d1ec61a0c256846102122202050c09700960b340de80250336028481180c116b2042c3298b7303fa176c4d441fd8f461d3c31a41ad8cc2141442140a180960b340de9023004a0284085804b059a06f404b85d3004a45640cd81951e9606b40fe83bb060624420fec303155906b632985d30f461d3c770879916f206b43ba8b70835b194c2e987a30eda3b84282867f0c8a19b43eb8c06812f012c16681bd004a066c8118097169104c628291d8812f3d2c811809701830654050c7fb037d025e08591590ca6030404b833d136225ec4e080a113690306085865307b2197438f87eb0baa028632c844b0cc60ae47a389b8812f194c3d1876d0f4a1d5c3b287b50142025c5da87fb0f9d025e32987a50eae1d943da844b012e04c2050cba3012e2e62012c1bd004a066c2dd90230b6e16ac4ab804b01421a3419e81ad018107363b18786835b0f6c2d581ad039a079c181897e83cf0eec0e789ae839b27ec4ee83bb05a506b641089f713b627cc4c189ed0a06198c3cd40c18ca626c44dd897b137a26d44dc844b0572152c2f58e5e8143408c2dd85b70b560f6c4ab865302161d943bf87b5014203040d684250c32184c2f685eb053a27c20d6c65316ea17245ca40c18ca6042c41080c1171902865a480a116862d3c54685030fc103063b2877f231102865e88bb112fa2f0a04ec42516b500960cd81bd00960094347833d066e141c2c48a37131e140c811898b077647540e788770ea6265c4c987450cfa1dc4256838921b900960fe81cd03ce06b408581fd0336194c025802507b61d943d1877f0eda02840608345013a0f6c225827916620c0456a42798ca61e8c3b682a1057209e2150c7a30eda447413ccadb05422aaa0dfc3150d2d030632980a102160f6c3b287b5018206fc6188abf163617b431941bf8bea2b943198a92818313ac28183bb0eea2be43bd8aa48143012c1618703032a028204ecbb5187a30cc4f08b21084a17ac04e40a182160f6c3d1876d0eca1dfc0508b790f9e1f6429980c1186227642f6809c818313944d140a182160f6c3d287570eca1ed404b8b5f0f322d3a04bc4eb0a0619641dd8775173900960f381ad03fa066c050804b018206541c5810b037e2de4025810b012e03040ca838b00fe00940df83910ca609e4182842710020c0440443058216194c3d1876d0f4a1d5c3ec85610602139455f41bf8ca61d943d287b50eae06fc5af844b153e472c5c541bf8a0619643ba8bd5156218cc58240a18bc6079c0d681fd033606f402582c30e6606541c582c3018600941c480970bc6042c02581bf01422fa4429848f07c902865af83050141009604b84fb0bc600942478568860b19bc8d341bf8bc60b0c39981950186025c085865300960c143d1876d07ae0f9424781bf0b810f963378569064e0e2422391a710c90f5e4e184e517c10c1616180c30a061e942148757091e13a4223832683cf07f40de8f4b037a41ac27d81ad03fa066c025813703ce042c32983d90cba1c7c3f585d30baa140c22582b90cc6262c4dc90bb0ef5079e08586530eca1e943d183e50f6a1d5c3b6819503ce0c145908301158d0c16329810b0f4a1d5c182844b0f3204c2182cab506022c320f3c65303ce194c18283010ff61f62182c97f157e1fec272427993862f84580827921e1079e27586590a060eec579877b154106b60fe819b037a06b40e6cf4b037906b62a4804b0216194c34581ad07b61d943bf87b5098a073459b89f718be2f3462b8c3915b20a7c21286670896186430b85750f1107360e681e706022c720f3c50308b906b602580c1032a06b418283d70d22140c32c8fbd08b9030606081e68d17152402586530d160f6c381819503591a2e16185e30e66065404b80c30cde012c0d6830507ae1a44281865908521d4c24787450ad20e248d390dc835b042c3b287a50f6a1d5c0d684c48c6b19645c84549809641ac27d81370a921ddc18087ea8a93042c1f281951722194c3d287570eca1ed42a48659102115265f18b0712c62aca0fec1fd04ef0cf419b898883fb06f42dd902307b607f434485b70b56066c32987650efe09dc31a8a8715e215244d746358d12194c1ed87650efe2a1c2f68613084a2b7c2a4899c868b2e8c5f48bfb18060a861dd912484ef012c81181fd037a16dc2dd85ab0336194c16182a1032a09da150c68907b61e943ab87650efe0d1415086350d1615243d9468b95fe1e64590463597a21e6461e42a18542273a1a2c6890f4a1d5c31a83450ac118d615087ef13620eec4e145c188521414423438b860a0f5c34885d10baa196428189ef0eae0e2a2b0c6591345152614f8fe10c290d1634487a30eda1e943ab87650efe139432c8c310fb217b431c42a18d121d943bf82a117f62c3460185eb0c710a8634487a30eda1d943bf84e517aa2fdc31c8b0483fb06f42dd902307b616dc0cd86530096042c3b287b5098a07f40ca827717221ed415081cd068a2baa13bc315037a012c161866f0ef22474349801d04ed117622e86630ef62ccc34d445d95ae476456842a18f6a2e440e6866322ea))) (q (q (ReplayFast.packedGroup 6 0x1e8e2ee845c8f370c6c505479994c6299a3cbc21b0f1707ec16947898576435a3c3c5b115d11dee2d88b648ef32b842588ae28eef19c48e9477580fe020419a411b823601521bbc08306ed168e05a82ae8977168c25d8f22823f12ec08f419b8172066a3b9c1d702b11db602985688a6714cc34bc3210d2d1d3e3a784ee8eaf4514157475581760aba0ffc03d1f5d06e632481ff03711d4e016905686ef0ddc0194751863624f20a0c14100121c623a7d0690e0d1d3618d8a308e8b170c12c473387060f1238fc4770e2f192c16c471585f60bdc0ee815882131a4431a810883670cd40d986948e0f177423043e381720f8a381c65323651ace11382d28d3710741d74697861e2a12348c2bb22650f661ec87ed17cd13be2778321062628ba31ecefb0c2e18f2347c6730d1b13b4326468b8b622e2a32ec3750c2d128e7c18188889f128c227445f88be112432cc3210636283a31ec11505b118d633a91d28c43443c2b54617857e0b0401944ed858a13b22e4d1450c591716245864c89db0b1c01944c189da23042608b548b830c6c1908a08897b12f45ae45a18cea1164163864c8b1305340c545098a122c2a2bac35706b238922b0ca09063222aa150c2a111ce142c47041b1929206c22a4c8ef0a0223920f2c1e5144d01a602e80688a6b19dc32645338a660c2418f88a68a672a2418688ba8a1b2cf41848adc8a130c4c52744ef89de2822283ccbb04a6093c11e8caa81e703cc07a864c89df0c6c57744eb86260c6445e44e9a2e22e1c2d88b9289cb0c6c1898aee898b0c4c57344b396ba233c2598b6a897719c42d0448f894e407425044878a163bda230c02508bb13d434a43eb87d6151a226d06d14f510fe32286808873195c3cb87b50d6619ea218c5ed21be44aa1f2c661060a1a6a1f1c0bb0a450f6e26a868087b3112c2268bdc87af10e421880c6879313e423943118622223a1c5c6710c9a0d162a99166864725640194315871e11da182c74d090d0b4e33a8f6c84cf095413342cfa22a1df2150c5030a0a237a14fc5030e2d09e618983c883fb152c33385eb03cf087c2c141e3861a22320e7c4190a35073620d87f1079506fe89d85c4837b1294253841d0a3d05960188164837318842b441b196a212dc46041ad96c612cc463419b818a10fa084c4571df503060e6852e81431d843da81ac809710641e3402581422dcc08480a1004a06f45c8804b16fa03045ac4109814200945c740a1804a06f415e80a1033604241928fbb11dd04260848b6e833b0a7430a4109837a012c8118b530976268c2ea82bd168604245ba85330bda16cc3c5419b814200945bb40c388ae1932050c0a1004a06f45cb82bd064a3eec46840a1804a02840619023037a066c31e82bd00962d144d283bb033a04245bf419d8bda0a742d982cf0c29066e02580c10e3e140c59f82a10776073c5ad85dd0b6a078c1878a8e8187408c01281bd01862e02084c5dd0d2a04243bc40c380962d7422282bd0336030c2ee85b50ef2065432c87550eae1dcc3dd87d71711066e15e81bf0186177434a810983620b62061cb4d0a1a2e4a050d02301410306281844b057a12ec06087530f6e19647b58195068645f2060c7450181028601281bd057a0424061810b0096028431e819b17e227145f68bf317be2c0c5cd864f06720eec1f187a317de1d3c3b685dd09ca1de45f58195033a16d40fe84ef17ad066e0508025037a0af45c181b903362df20dccb1918560c8c7dd88e6833702840258025037a0af408586510c7a2b9c5a289a505a60ce42ee87a30ef21d3c0ca87988143012c012830503ce16ac01281bd057a1944050919f037230dc32e8b1d1872066c4ed41b99722467c0dc879722562e3a050c025037a028413c419b8672468a050c1e7004a06f408580a107b20af4085819b032a0a7a0dcc44b0e861d4422f846103721962050c5ab01422d3456f899d0cae12ec2ea83391229028628185ab0776174c0508f4910ee16d45c441e7809600940f383058e3e2d7c5a9830516b10c2e1ac87ae860b2b8459f899f16ba0eec19c864f09d5079e0258025037a0af40df81950216079c8cf8b7308960c2c3a0874f0cb20c12185c2bd0183030423041e7804a06f40f3827996ee2b941858a9306463da446241e7809600940de82bd021206fc0ce81e7032a030c0858279060b0f640cd42798bba042c28186590eae1eec3ba908504f22d345a38adf06161c2454642798a060eec2e982790a9a07f4851919b0a32135c76342799712235c57441e7857a06fc0ca810b03ce2dcc1ed819b233e140c32c87510ec214bc4108b4883cf0af40df81950216079c5bc810b057a06fc0ca81e707b6194413c41fd8a9a19c476c864d08ae07f213ccb4313462b945ba8533067209e20f3c3db060a066e32881e703362d3a182c3db0ca219643ab87a501420eec56f8339133902860e78b9311ae2bb2012c025014216ec8118305144e28ac5128a31143e14345164305857a0b5c16c8f350ac606c434a42d387b62df45738b45134a2dfc19c83e285432d6459f871516ad0a7e79a8f2884f317b414f910483fb0e7477d856c83cf2bc419c89ae833707f43d1874f0f310426093821905b5030608182d88143009402590230142289c50f8a250a6a28c45158503077621dc7a58a2881433d7c04bc67f0d0a) (ReplayFast.packedGroup 6 0x7140e18ce919ea336c66e80f70782253c2f7ccf3030a3f321e0c61119f2477c822917880ff035c1b983fb00be037c81e90e1130e33d481983c1038e07140e18ce919b633740c2807f19e63c748058cf90e763e7c43083a308f615fc867851185de338a1e0c98719ea40f48708ceb01be035c1b9805d07f601ec4c583a30e463e7c396873b1f4a0f0421585110a4a18342f782b519f245e41b3498b81be15cc7cb8f0b19c20074117822719c5261e81e90e101ae0fec295842b0e763e7c430848308fe336c6798185206526161fd83731f3e0e8c4c1c573048233847bb897a90ff0a0c142828919ca338c43f8cf8930305844bfc35f03dd25c6204897119e925f6804895c92f708d46714977848233824aad03319cd23d67f586fd92b6338a2fec9551e15096614782590dfa17f2049c093083223d24b9c1691f0d25c620183fd19de33c4041887092df0f341e2496d838a070c66d8cdd229e217a4b5c24d18ed258e8798ce492bf090c670495d8d5e33aa4add003098308bc67044bd898212f23e4c2d71eb2013c0974499892a1264102417f82fe327c0b68dba82ff05fc3e443d392b6369c1e98cf092b70f541e78cee92b3059c0a24957883e16e42cd8031076925460e284810289253e1fe852d085d253607488308f430b7c3d0494b80a204d2288c3cf0a2116262c481ae929343cc7bb827e928f1b141f880110741247e48f8e5304a6328248fc247049232d2170c2e11bad242e19a81d9065d2286450890b18fe08e463e490b847e094469a48a19a922284644482986720cec48548078a6e1a523bac4d5099a14622bbc5770eea0c844034775905244242d585dd003200a4483891f0ee9173622885cc927b0e24481493b8c0e45ca414c5770b6620a23fdc0bf0c15139e2f184e68b97177485944e789ee0e543fd41bf8776174c0df84e68aef20b42bb802b004e006401485cb228d1b9e3738d70924b347c6ff81a71ae9248e29e862e8aef094c2bb41738bc605ca2bcc1a71a4115de2bb85ab22b220b22bbc5ab0aee00a42bc45778b56244c040807f0aed247e10d86490ad515de2bb833490b301f404089228aef15dc32288588af30894040807f123e0cd22bbc0bf0c1600a411485790af615da491c5e504f9247e3229180922702d480d491185861dd242cc67f10b515de05f860b005208a40418caf0102243c65b857710b1243e65485c3196d24260d281ec920f020403f90988f3f1e7c7e181988af333242bc8cac91bb178c46e49038bc615a20a5c1130296131c0c748f789ee0e547e0883c8ccf1544108883c8a9314ac0e481ee85430a842a488f683cf199c0f348ff8b52450c174864c91f3123479148f587060f2a479c0f3006523c615f82d691df179410a8c9491d717942b546358c6a00ca182c661060a3d4a397c4f5033d0e36349827c86e30dc41e0872f071923a6228907891cf443427884c300a211c2472c4210c0d238630e860491bf178c2b848db8356068c68848d783f60bbc11248d5838e035c36748d388220eca462c6510ec9229e4538ce291770384454ceff003e3c2a453cd73034a35da452c30315b9208e2e1882283e3032c0d58ccb1faa07c2450c2371a6d225e01b8fce911305a40bc817d192d220e0f0852290ff080c2c6822690f70bbc1b1479d8802102c6a9478b81be0daa3b7c1c50edd1dce0e281690edf3e4409f476b81c201ca3b3c045043617942b4475b81ae3e7238dc54d0b6e15aa388c20304491c3607b87728df3105c1be83b48d570aec02782d88caf178413d45c781de056a2c1c1510321160623e84ed05a514461fd842c89c3088c10d44a58c2e00cc08882d888fb154c1d485a488630aec3c586b2880b04ac7ac43f78c96191425243618c8a0b5a14cc4f707ed095e22a847083f30d341b141d58ed61ee2043c54b0bda195c18783210d5610c4858808703aa07e430a877f0f021dbc3b491250b8e1604146847f068e1c347cf886083f3195c2f6854b0d5642c404381d508620c8418786890c9e0a7414c82350b061d9c3b4876f0f0244942e38361080a149c0fc86a508fa138428887110eb507e60fc86f904ad10c62a585ed0cae10c433d82350f39036606c871a90ef164428e487588124022438c0e100be07847fa486188060dcc1d0485f81ee464a42bc1d31ec1214e665904b02c520be417831b0fd1213e11d8e66908f018402f8190905f20ac40dc81b085220bc2828503108d0b8617182e11b7d211603180610c92190417d48438bca3f042b745bf878e177c2df90528b73166c1134433886616e241fc5e7237120f62f190809077032c82447b38bca1eca41cc66f07b520d60188e5c90671a2488e482780b6209a418c0591f1d20860e3904687e3016464c43ef87e21a4c1f7479180723f3a389c167225a3cac3c8801100061c4a401c0771005206610a8280902f01441ce481585820b62408c4d10cc9202626885409003182c31447b18f6244aa3fdc07d01060fd23fac153094e1a6c25247ef82a60bea31ac4ed0c691fb60a482fa8fd7153c1c985688aeb15d4744835f1c5d1f8e2b8856b0a9e0e723f0c54b22611f66324864105f11f5e01d81c7011516662cc864c8e9f19cc2d247078e0e1d3c3e7c2151e511a3633984550d191ece2a882110ad51ebe02881328f53115c1c340c38cea030a31ec2190c79)) (q (ReplayFast.packedGroup 6 0x33c4413814f138a31dc0eb8cdf0df233b40f98ce300b6070406280b9052202cc377820319b6077c67a852b06b207bc0b08875092627341d6420383e6338c4cd8cf1104e0a4437c8ced0db211ec10141d7933633c441386f919da07cc67180c500f601dc0548cef19ba0df40eb81d919b633a436c847b0759273e2498cda904f035c66f414f8ae6271463b8cdf0df233b44cd8cf103e6338c06280b9075e0ecc855801f06ea11ec67783ef00d601ec8708161029e336c4138ce903b2078466e8cf509c62d0a37cc1f319c61be44aac23b18ed1be637c8cdb139e06144aa49cf933633c437c8cdb19be077c67a852b19e6151443a847f118e053c5b1487590ea33ca37cc99b19e20ff40f98ce30382337c06b86f9090633d40f081db19d2337486d829105ce01dc418816102ce255463b46f9933633c466f80d707fa1be467481d919ba273c0b48802939f07cc671828519ce266c6788cdf07fa035c3898c7703e61bf237cc99b19e2337c1fe80d70e2631dc05c86f8939b007c035499b938a31dc7cc8ce103e6266a4e5c23719c527160f9898c8c3f187c22149b581aa337a4aac0b900e5225e2c882268fb305b463b47ab82d2337a37cc2e31369080e06280b922aa3c2a0f9c1c10172080c66d81dd03be33a467a8cdf0df207cc3ec822b044a3de400e8ce100d606146798897049214a467c8cf7081a1a6481d859119d61eac67647d98df207cc1018cdb01720534035804519c209241208cf70e1e339a37cc0b902c21be463b806b008a3384120895484071f641018c7702da07ca438c6dd0e560e923ecc0b9044a00743ec816100d61be463b47d9844a007405c8f0b03e5080e4e285730172272c2c6859119f233b4818840b017240ec67582df19be080c6788f9919c221c43ec8ce88407102c1b780d704060e8c674872703b2078479590db10ae33d24e5c223139333dc4de89c7849e339a4e2c0b91f51270e2058cf883e707cc66f49c19e5a051244bc9c1029a3de444b822a938302e4035801d008a089c44bcce10b1a092467b487582fa337a3d5c47f10ea144c3ac87268df305e466f46a389060e920f9cc7703e61522101c1c1052a102c101848319ea076c66e90db00ee20c2101c3f11f2a01e40068ce5074e15cc87941f3827a33dc63b80d110f23ddc67685730b1a33e42058d670aca33aa09ec25318ed008e1018ce500f207ec66d86f9090633d40f0847b0ae60f8c6708cdb090633d40f98029004600740638413083233c4677813d1e1631da09ec37300ba00dc7ee87ab0e4604f435146f9840633940fd8ce108f600c40148023051e33e437c8f1d19ea120c676859b083e0ed237cc28f19f20a0c67388970df126fe0ee815e937b037c1138f0b008a011c15b470f85de1c3c7ff8cf08e1f40f46758cdf05de33a41ac89b105be1c3c7fd82268e1f15cc2c8858d19da33e41fe836f052a0e8c387872692bb3ddc2a4c24719c1034e06981790a91116e03182ed0c9a0dec07d845508b521c60708cdf038a244c3578f0b10e233ac00e8cf506de089c241857312b926ee1718ce919be05a40e28249045e09044898cf719c6339c81e80df0bfa3c2c675897105be00741b782270ae62354678887119ea120c4aed0170289235681e8ceb06de0b7c4b880df19be244c0b481c500be01fc67783a30e4e3cac0a2813f0692120c86d916d055e33d40ed841905550b8e66f8169038a0174171895d19e20ff41178ce30492090467b8ce7207a037c7858ceb003a0dbc11385730b1a0e8c67c87270e560a5479588d5001204fa4aec99b0fb325740708343027217f43ec89bb1ffe26e24ddc389041a15b24dcc24119cd26de1718cda936b3e5c67049b38a4633d236cc1d100b20b9c0058fa51de61bc400782208017002400586d891b3184446c49b1838a071c66d82ef19d1225e2c68cf7017602e405a889718ee26541228ce6912f16341258cf68353038c67883fb07fa0ffc2008cef19da33d467c837d093606a237cc0df18ee038c678823b19c6225c37c8226912f037c63b823b19c6225c67689b1044d225e66f80df18ee059c0e2807900ae038c67880c9017602e43898483112e11ec67a86b10d721c6439f828f19f23f4c3068fe70a4126c601880bb075d1be61fd83fd07fe33bc6768cf509321be2254c3ff095113060708f970981268e02284c082831cec39b8f93028126867cb8f0b19c2007c4cec997133708bc67149978b2243441d7499580be037c063497385be0bbc4b98cda90bf411442f43c181520d1a01ac0c9016e225c7e7823b19c200d467181fb06ed019e0338189131e05440b080e319e2032405d89931f6233b47ee82530e5633dc35c88970781264e0718cf119be032405d80b919d643843c886b90e7e10ac292852b0a3633d2179c2ed05e60732146c079051a3e924c8c24d19cd263e4c38193130e31dc0a8898f19e20ff41fd840119da33bc67c86f90b3626324c7c98718ee0fe40a8814d11a633b4204909119e9234e46983ad0ce60e04176898d8476338a4c3c185130d1c96142828b19ce1c946724987931a261c678498d82a20ff41fd8ced13173c8c6774987930e03840c94987832605440a6806107f222a4676840319de020c0634985a3263372396c37b21b10f062b28ce080ff035c02e83fb00f601fc673887f130a1cec7d281c70392) (ReplayFast.packedGroup 6 0x33b40808ce30afe02a466d819505ca05ba0cac0a919b6040467182e5000a33b420580a919b6072c00a807700b21b3c39586cd0dea0404671857f0027088400983a282df001467680a919b6039c01080270166032441380c719e2104c2078cf5209e33ba080c093032a001467680a90042009c01680b302de089416f82c7020211641df83f90812031c1f18cf4877f02a466d81cb00ee005407382918f5620c20b7c573000a33b40548cdb01ce0084013802d0166032441380c719e2104c207822519ea33bc16f904e815b02a41728cda800b001416f80a919b600b411282e519c50016002841d19ea02a466d83f903a61044678882701ce005420b8cef00f620c40b080bb003601ac3ec40058036001467880ad1e0631da056c0ad19ce00bc1d7823719c616441288cf6815b0014678802701661e4a002c02f075e15cc1d680a919b6005441380ad19ea1234679852718ee0efc213816f19ce1b6c79582910dea1adc6718fcf000a0882293c1d702d6337a1dfc02f075a02b467a848d0152109c795816f0d6e0efc4e540ad904e00bc1d78573075a116423d80a919b6005407381d307fe3bcc03b800b19ba338c07e80ac877f26d43c8825119d621dc67b4291805a02cc14883be884f02a466d80e708f612340b78142877f02a466d801501ce008401380b3018e26540648c7719be059c0e2813f10623cac00086b71f9d0a4600885b919f10a2e05489b6850b26544aa426f883233ba0ccc0e70842106c67a819919dd07d611b8c76828f008401380b30192209c063841519e102a605480f799c6036e117823504763384673900318ed02a607b80a8815b16542ce864c815300b41124093805a089a00ac015005a089400a80a919f20a3c672829519d20cac66e802f004e008400d842701ce02cc1778101012633b406d8f2f19ea33bc0cc86e31f2625cc66f4093805e009c010801b002a02a467c828f19ca109c14a8ce906560bbc08083490512339c8b2826d05b602b467783cb01263f7a056c02f004e008400d8015015233e41478ce5084e0a54674832b05de040422c8cdb05be33741448ce722ca09bc05780e7015a33d428c81470902201c6794147850a051a056c4e30906413c2fb8c0881530054073802d0152107c210841b19da33d467780ad04520b7c0fa8cdb0906215c142cf2d10c107d60168015015a08a407bc2c701ee0bbc19840ad8152107c676841b19de0dcc2108cf5002a02c4073802f00360084013857307461c8c3708427033202b407f8cdc81f716341298cf68153009c0108015005e006c21380a90c1602b62c98598815300bc00a80e7016603ec07f845919b60f2c66e8cef0c1615cc2cd8ced0f3e26ca00ac021004e00b40598ce305260a141458cf919ce339400a825f0556181a00acce3052633e420d8cef083e33b41b9842119ea00842938cf1051633941428ce7052233a405680a901ce00bc00d8027084e0cac66e84e303321b8c3728731077e33ac8b58ce103ea005401b903d18ed149e1498cf901661054392450f8a4e100402b8fe117222dcc217850f0d5112a60e484a88a23016402d851119b50046200840b080e33c46768cef01061e4a003c1d100b2209c0b380070dee1ac435a8f850da6256409f847b0012004436c8cf912ae33b41fe878d051a15cc4b146f7904e3f3a003c1d100b2209c0008007000600dc09f8ce10dba3e4c7bb872b0ae61e34676859b19f21b6620082951f49183e0718f0b0c1e1b464d18ce28c1f038c785801f1f3233842fe89970e1e33b42c2c9bb19b51256068817b1f9d0d4e1a981c919bd0d4e205828f00f20d4c2c2857f0929161603c828f08160d4c02e88270d9a1bd4367872b0e321ac4059878d0d460e940038cdb08f63f3c4ae816119c61e840ae435380ba209c367872b0e321ac405985730f1a1a8c1d2800719b611ec7e7816102b2057416380fb0e11096e413805d207a337c67581c91f45034e1a9882719be07247bd80d2848b0acc1308419048a33bc7ee87230dee1304672828f0b86096a260c26d0a910fc61478744848b15cc1228c7707e212564ae8ce287e32554122c0b319be244c03f8cef0832265211ccf97048a3382119cfeb0382338a101c0e1082602cc4898feb0982338a0f9c3f10741075e05981d7003e08cc67b80d501c23c040f982030319035600f806f19ce21fc66f80d506fa33bc03d837519d60dfc01780b319e20fbc1e983fb047233cc296842b101e1cdc38c81c519b61b4424d810702bd08e6866859112f508ce0eb801f1e1a271a101c49b115107ce20e848d2121075e20e8cdf0d360eb423d848d093633cc66d81d719c6166c2c88cf919ee15dc0f98203046633c2101c401040507ce059828903e508ce07086af1f2e0ada101c1c500b2209c296860f028210ba0ebc41d075a126c66d849508f61a6c2b984c119e2075c41381c119ee162c2c28cf90526200c36c8cdd065233a20f9c99519cd075e2608cf1080233e48138cf7038308cc11c8ce12006339a0a7c35903dd02ce4cd8cf101660fec67783ff19ea1be4676814f11f233ca0a7c1f319c6266c67880b307fe33d40f08ce903be336c1738cdf03b6436c413852d02d60d643b740b3933633c44138cdf138a31dc0598ce903ba336c0b481e119ea14ac0ec90db03e6338c172876f06be256c67340b39336))))) (q (q (q (ReplayFast.packedGroup 6 0x16466f81c5028633c441383fd0e321ba4006848319ea11ec0378cf900fe33bc20d80b313021494290400d99be016c66d814319e2209c0be8ce710fe0ff40e2894702fa339c43f805b19b6050c67883fd19be0714413800d03e504061fe81c502d612040a3800d128d01be0be8ce710fe050c678882719be016c66d81c500b21004308806f19da0404679816b129e12040a0410199da050c678810112f5051e0b5814680df050c678840102fa339c43f882719be016c66d81c500b205a41af81d719ea14ac03786e90e3201e4004823519ca1dbc67182df0e2105f606f90031e16338400f817d133a33b20bec58500b7016c67881439f32338430789b880df26d44bf405b82fa337c02d81c9038e070c67a8ce919ba126c24e8ced00fe33bc20c896d078a0ca489f405b8166016c67380df1226050c0378cf5083223d20a1ccdf19de01fc0a18cec80df016c67389130166066467c819500de0df44cb86d0832b0ffc27f805b19ce40f467580df032a209c211817d08f633b41b783a10e4e3e7c3ac873b0a2610bc2f885f300e6096c0c285451039066620d899482fb0014059815f02b207d4678817d19da337c03f8cef0406016c0cc8ce68407337c05981c9038633d466e841910be146a0fac17d19da0014059815f130e0614679816119be080c67a81c90a5211fc0cc8ce7136a0d7c0f786ed1f3e25f20ccc70f0df905f60b08cdf03ae33d40e48143117633c20a1c05b19ce037c4d0405b832a21fc14b8cdf104e108c00280b3028633b41af817d02c206140eb81ef19ea151437483ff00b63c8c0af8cef21d214441b1880a80b7337c1af816103de1ba443f829702a2127c24b81990e32016c8a18ce2833301e403b880d19ca3374195836282fb337c4138423000a02cc0ac8493093633cc67a854502fa0ffc3e587c70de5065666f80050a5614b42f78cf48287050c0c28fb312ed050e4bd8cdf00fe050c6774147838a12040f941438106017c002824119c207ec022803300e20e0c7bc91610319040666f807f19de04040c28cdb02863e7c0a38ce7032a33ac4c1816e832b017c002804706ee07ec4bb416f87fa1b7a0a3d003137633820a1c101030a336c66f807f19de020c059814319ce265406f90030bfa4344670857305c6235467441438dda337c0c28cdb038a05841fe805d104e0014144835f13023e940f5852b00ee06844c28cf48203337c03f8cef07fa40cc039807101f6339c05d801f1f3e1cec4b780d881f70ff48a4807119d600741b782270ae60e8a056c41d01520ed424c8226815300c4113409399f2094c1238cf719c216347bb406b806e125466f4015802a339c67b806b01c225aa035c41519ce25ec05980698b1a44e200accf7002a183c2c6898d18ed008622084f30885005620a8cf70c361822009c22505de336c0b6801319da089c2b980b301f633e40088d6701a2337a009c89719ee26f409e400b98ee004c00a80b31fee002a00ac0050052006401580830aee33bc67b840319da162c8a3401380c62632005c96b19cd00160598027004200bc0028ced0202337400583f90812100c1fe8cf519de33c41e283d722c5002e0058cf5015a004c0808cdd000a33b40548cdb002a039c00d8021004e02cc0348ce7200a33c466f81c50e2631dc4ca80df083201ac677816100f61b12034c06912f5004e0058cf5015a02a466d816f0152336c0348ce305ca02a466d847b002a039c0098cf9032a0a42009c06919c6001467680a919b6016400a857f01263e947cf86f10025024e0058cf50042009c059807b19de10641df406980d2001467680a919b6039c016814718ee024c2b983a50e4e3cac11282df02da050a034c0a919b601a40a387d880d301a463b81478202337407f802f00360084013802d044a089c3478587139101a60548cdb08f601a40058cf5015a0054073802d028e1b240b7c1c519bd051e0058cf5005e02cc03d800119de3f3c20c83c50d72146c1e6873f1fd101a60058cf5015a001467680a919b6008401380b319e2104c66f80c7038a038463b816700d211ec240909119e503f62b28cf680d30014676801500d102b601080270166032441380c7082633c2005c02d0016338c05682df044902b60058ce3015a02a466d81d3000a33b4241810119ba005407380fd1de601e41958ce481fb00b407e40ad8016338c0168ce9051602b407ec16f0ae6089a056cce9000a33b407380a919b60a2c42b86dd0e56002c67181d30906040466e80fd002a00b4779800d074e15cc0ca822919f2422434c8848801702b40028ced028e33e42bf80a919b6074c241801501ce05bc0058ef2828f06540a38cde832b00bc03d819519dd051e0a380a919b6074c0028ced0906005407381690d89065620d83ca820306640ca8cf90202338c01380b3028e0a140ca8cf90152336c0e58077000a33b402c801507f2106c21086cf19de33d4395837309060e820ccc0a919b6040467182e519ce0404671800519da0664674822112e207d2110cce7033233a44da819519f202a466d81cb00ee0014676801501ce3bcc23d848319ea10844414199936a065467c810119c602a466d81cb00ee00146768059002a008401380b304421b1c3d386e108f6120c67a8199077f0f8c0634221800a33b4010802701660fe41fe80c719e203840fa4195800a) (q (ReplayFast.packedGroup 6 0x1fe2f082a90c5d01c630b82da80df0e5c875406b8d564092034c5530752167a033c04f008a063a02dc2bb05a5015e27885468073076c0e740379e721cba01ac31b1135008e3c2854b0155008633791591ece246417c915f0b8a1c3200ac06300b5004e444817e80230d042ed8268801b17942b7400b8c92190417b400789c63fca002c0d72041000e7bc81fb1eee0acc3b880531eb2086a000c00d18ee2634000800d18ee000c01a8ce880070004058800d18ee000c00285488003002c673800d18ee08dc671800b19ce00040068c77000e257a005c001002a003463b80e319e226340058ced07fe100467a8cf90b3602b2005c00d07fa102c2048cf119f2002c67a400783f6003463b8227000e339c1288cf710f216344e18cec800f005405980e3002233c467c83fd0b3633b2002c01503f6089c33980b7016a003463b800505d21cb41268ceb0026339a000c015016e02d40068c77000a000406d8ce300060ba4178824d048e339c67081fb00b6004c67540038042336c00a80c9001a31dc112822b1ef23384121824b19ce33dc071859119e2337c67680230e2500060108cdb002a03240068c7700ae33a40e88cdf02ce000467182e7047e08c467b800319c100060038ce7000233a40068c771ef2338401b80150042336c66f816701c633c40e880c900ae1c44672828d0d6a1bda003c001001a31dc1218237000e33840fd8ce2800f003463b8237044a338a000cce90072338c003800900020b7c0108cdb03a20054064800d18ee337c0b38f7f1f9d001e16f8007002a03240068c7700ae33c40718cdf1042339a02dc1fb0e59001e0068c770042336c16f800719bd000e02d871910621ac40018fce80b700540108cdb0192003463b8009027e15947958ceb0d6e1e4201cc021043a0bd2010c0f700420b7c01c870b19be003463b82ef136233a41ac8347006b0a540494021806a003463b802119c625743388066804302cc0028157006a003402d80391f0a005401080e319e200d423d83fd21da21841d28cf919de15cc2bd88e119ed019e01c8f85002a008401a847b001a31dc4ae85732286125c67681a90749016e0c9849319d900e601a800d18ee036c671895d0ce200e4679848b040a089400a802101c633c466f8035007233cc2488cf50a56036c67186e90192003463b82ef02f226c40a78ce8807300d400a800d18ee036c671895d0ce21ac466f80c9016e02d4002817b00d61e446708ceb1ef207ec176872c806b003463b8991000a02cc0af800d18ee00d467482ef131900d600a803919da0014059815f02b2263c0b0800d18ee00d4671823119c2016c2b9857f0af633e467b861d0aca264c3028cee80b70054064800d18ee08c46708d67047e03f46754035802a337c0e3803919da003463b80e319e20014059815f02b2263c0b082df0192015c4ae857306b2359c0338ceb19de00d417986b10d6a33e438583c10db100e600280b302be05644c78161002a02ec0068c771f6200e40728993131500e600280b302be005405d800d11a631da010c02119cd005600a8021801a25aa00ac00d18ee339c02d8cf7002a036c671859112b9005600a80b3007233940408020807300e4677801500b633dc05980db19c601a47f5882319f100e600a80b3010600867f580f6802b33b400a805b19ee00e4349806f00fe01c47e882b519f233c4306802119c616d44a4402184c20fe40068c77046233841368ce506a607dc010407f81ee01bc154869300b600541fc8cf71292163467c807f19e2034c0688cde81a71c447bc827e81a3003463b80d1000a02cc0bc8d6719d60fa421e872f229501fe037805b19ee003463b824519ea0d4c2608ce480df016c67b82b3001a31dc06d8ce30a9216d47bb403980b633dc0068c77007240641598623048e08ec6708ce30fb63dda01cc00d18ee1a5413a85488043096467a85c304dd00560378ce30ae6016c67b801500e233e42bf8ced215600e4678862721c63c1420882b10042410201cc01500de338c0068c7700720abc136823119c100e6413805b19ee00540388cf900de338c2bf8ced0ae642ac677840700f60a4c0068c7719ca07dc2e1803919d60dd428e83b10d361d5467a826107e2143c37d8cf32282273a01cc5c30846101c01c83d306e101c630e82b4802b01bc671857300b633dc00a861d0c4e33e467882930afe33b40598011001a31dc02b8071215610746778cf500f6034a00ac06f19c615cc00a8ced0afe180c67c401580b615cc0378ce3002a33c405990ab00e2107403f841f19f101fe67a8cef07f601ec0068c7700ae0a4c069407180ca01c406340158ae602cc00a8cf90afe33b4208879300e300ac1d7406f8ae600344ae8c7680b704f4006c00d00b602ec0378ce700e2016c0068cf7038243446714071a00640ec15b406f80b602ec006823919ed016e0068cf7138e003467b85770166037c119400d828633c44138cdf00b6336c0e2805902fa339c43f806f19f20034676858b204e42ac00f80d519de01c467a90e90a561ba44c0400d99be016c66d816900de33e40a18cf119be01fc677841b00b6336c00280b3001a11ec2418cf501f601dc66e9193208a146a07dccdf00b6336c0a18cf1104e05f4673887f07fa071402c8fa51f3e050407d8fb319c608b4670414182fa339c43f805b19b6) (ReplayFast.packedGroup 6 0x35840c3904d1b59033e05880af02c20512047ce2704b210ba045c03b1eee3ecc0fd8225015e15cc0b082df011612041a9408b851200ec02f80451e163ddc7d980b503f608948b9843704c2161c33982df01c202ec05c90030d96022c17488ff0186023c1e581a701060de41f7832b0a46001a047c1fb1eee3ecc112917305d2061c16c85b7069233442fd81da81170a2414a8d3f1c3e3a2482681871b1d00ee7d98261015e400c04582950512023c01d88d7030a3a2201dc0451e163ddc02f8fb3016a07ec11291730b0e19cc0b090030d96373c6e38db319fe061c17488ff1ad2030c22a85b7007606ac26b8525206d023e0458289052a01147858f771f6602d40fd822522e610dc13080b10b0e19cc2b9816101c2400c36584ad011e371c6e683a305d223fc0c681a701060db41bc80fd0656033a047c289052a02bc7d98161008a3c2c07090030d96235c0c08d3f1d0e387c6c7852d007606ac81b408b80be01147858f771f6602d40fd822522e6161c33990030116374471388d7030a0bb443d81511d163a84326835906f9022e02f80451e163ddc7d980b503f608948b98261016202bc2c3867320061b2c143808b087e023c46b82ed10f60544718864d06be0df62db84550ef22bba047c0451e163ddc7d980b503f608948b985870ce615cc07080c90d9637dc6858dd905d223fc0c681a701060db41bc8df101fa0df40478de2811705840c281871b7a342c6b7803b03560d7c045443f9bfa235c756443784c23ecc0fd822505be400c3658417086e109c46b82ed065d10de21b828f0512386c69c8e77209a061c6c44437885e0a0c7418d3d1c3a061c8268d8c885f3a846a58e27030e41346cc4427a006106421344179eee07ec11285731f66058480184170832107c213cdc50506374220fc4ad008a3c2c7bb858703f6089433980e1017602e405a8fb300be0bb40a8864d0b6e107629184550a8a04a220cd003052a0a3c1448dc111ae39ba20bc0b1015e051616f848110e20512207c40f1d2a0a3c739440f85060a2473e43b9839623fa1a9c3530289096e0e984831382096a1c1c1c503a238b203bc0770771020e041864d0706069a204c403080e040475a83d51ac5101e75783d51aad100e71d83d51a5d0fee75a83cf1d91072e77390ae81af100402c8077039603b4075883101ae388a003ce931d1e3a7474b8e991c160f3c00343f986be1dca1f9c401051218442ff43ed8cea129c647864b01850f5e38e86d487a73adc3088e9285370a6c15189f887a3115423b43c586de0f12061c0c30c690f2e6a38e25209a365a1b9c3731c4d0f1602e840b1f410f060d3818c877f19cc15d82f8876b06848c943a39b9a36cc2968dce8743020c1d081b0819f0e8c06780d719f90e8e1be842b0e761cf47cf86ef0746032c6ed8d03011e37921d8c54d0ecd0e861c1878881fb377c07e8d0507aa37ba1bec6bf0d863e7c39f83a3085637a42968db682d707140b5813e86ef41346c940cb9d26388c7048d430a5a032a1b9c1011d290d6e1b9848106b63a421b9cdd309023a9a1b8c4010c2210ba1a9c40b10e1096612c848110e10d1e0d58f80865311a478d4323a2ee252c2b743178cde4482179c2f315d90c5621d862c85e72e4c18b8a2c8153265c2c880a885e3414481a426d84da3cca173c5030a022db2145c28b1e2d069e02f804311e503ae20088d8819b00ec066826501d504360ee83671f8d03ae07581a7021903d632682d901ea1cb203cc07905063e92172c0e308850b8e23d844f170212dc46741d78d26151a0e7c1d7039d0a4e03c80751a750a3627984370c5e0fcc06e828c8523113c5b5428d87e6456c1f64135805e007c09a428b8d36323a142cf39129509d6228906684df258453f426b84d6286418c88b884d70c4c18f889a83d30c843cd41c3886e18ba091c873125207a449740f981f226fa089c113024600ca065c1c3019509a62ec8638829f0c0c0a7425b88121a8a080c0d7020109660b5895084a3198449c40d9880203620e4c0e3039101a63388068849713dc18a42458552195a121c67108f9090622888e6847f00ac41a41a9835212ca11cc54f0c7508de5b08b790a0a2dba0f7c04f1ec905a60e2816903dd032e06589088467190c8bf422d8a0a1f0209dc13b1be508861138f770aa215aa10ec72b02dd02ae2eb80aa84171534472859e840b088c105420389ea403a0fec3570f0507de278854283eb132443441f389e220220f1c5b722b1076e226831b0642285a0ebc1d718b217d462e41d78bda17c462a41cf98b6318c2f58c608393105430f41c18ce2129a0d8c4a502423d620d6c34101123bb413541a9835212e425f8b508353230425888c2833306c40d68b54832b1d4c8bb417f894e03bc247417d8b5e07f20bdc85d06cd008616183490042452a0bcd15d05f5059e2ee856a82af10fc16b410985760422068c349058641fa033c1511ee2019c276879681670344059414f8612078a0a3ca8b061a22f20a1cf750d410506032865c827b32fc1e88cbc81fb377c6ee40fb81f6228c18488aa81f70c7c1868a8481ef0e041d640e5803a00b409740df87960fba06dc40909060e9a06ac0f51241034e15d87890645027e81c821500190126024809e81a308f448f40b3923e08ec1178ca6815b40e42b640ab884a184a049c5df1dd1))) (q (q (ReplayFast.packedGroup 6 0x8947d990031e163ddc8b985650076058416f80e1019216dc3b8807b1a4e355c6a18001038a1e7430880e902c620c443386db05260c84353916504c20a9203dc039002202c401d80451e163ddc02f8fb3016a07ec11291730b0e058416f80c900ea01ec6bf8e4301d2100441881d103a638ac0678e4080f700e400880b100b2011436581fb044a3ecc8018f0b1eee45cc2b2803b02c20b7c06481c500f236946cd8d9308020f5401e872104c209948b28d8a80f3071403a80e910a620c420084068073004405880451e163ecc0fd822505be038480186cb1d22354c75b8e3d030e3684826826104ca459473c4011808a3c2c7bb8fb303f608948b986cb2006032407082df0ce6161c01d85650162004403c857302c203346a28d4d1a523584000836f038a102c1af80e902c601dc418876f0dba345c03d85250e5635641d380db08f600e46af40cd808a3c2c7bb805f1f6602d40fd822522e61b2c80180c901c20b7c339858700761594058801100f2058403a80cd1b023924074840b1062074c1c18e47019f0ba406183e2819b01d47d9816103f6011411282df1e1603840649003038a033474d8d9508162532066c0751f6605840fd8045044a0b7c78580e1019202ec05c86cb019a102c0a2826104ca459474040cd838a01647ca8719106211ec24186e901d2033c6d5407980b205840c38e991d9e39146ae80f308160d7c0e280750e3201dc7ca86e91c2a120c0f583b51d9500461fe80b100b200ec0228f0b1eee3ecc0fd822522e615cc0b082df0192400c365820d019a05a40f8816f04b61c9c3948f9f1e561bbc353875d0e7604fc0c38d631a5631b4637835f0c2203640e281eb054a01e4008413f8b5615cc0b082df000216dc3b880e902c604fc69781d10c220fcc3d88b9283e305a40fd86cb008a08947d990031e1603247bb8573007602c4066917302c20b7c05d80b91a9e354469281870c2216dc3b881f110ce0c6c7ac87f682d307ec3658045044a3ecc8018f0b01923ddc2b9803b016203341fe80b522e6161c339816105be02ec05c8075032e05a40c381f11afa03a441881d103a638a471c88ff09120f8a0f8c3fd00b207147ca8719106211ec24186e901d2033c6ce416987fa04e402c816105be017c1f68e37038a3e5438c84830dd23acc067c5210a4a0d7c0b440cd819a061c7508e251a8e3a3c0e28075078903360b082df019a00046918d41043a058a066c3fd00ea065c7108d91038a2532058c03b008a3c2c7bb8fb303f608948b9857301c2400c36580b1019a033c6d98cff1b9a373c0c38d690aca06ac6e481ff20a205ba067c0451e163ddc0fd822522e600ec05880cd0ae603843658565019e37dc0d2cd0b1bc6065e1ea803d06de1b5c0b740cf80be01147858f771f6602d40fd822522e600ec05880cf030e158c2db8565019a01742c3867302c2038406480bb0d96102c0cb8db91a0e35b403a81ab06be3e046e982e911fe030c22a84d70a4a3c3c0f8873301f9065e0588f7703f608948b9803b019e15943b885b7019a400c3088197077e0d8c179419780be01147858f77016a07ec11291730ac615943b885b7007602c406685870ce6038405d86cb05d223fc061845509ae3c3c39980fd1695033e066805d008a3c2c7bb858703f6089433980e1019202ec05c80b51f661b2c02f8d091bfa37cc6dd8075081618440c681a706be033c174808306f60fbc07e8adf109a2d2a067c3bf1baa086c0e382611f19033602e80451e163ddc0fd82251f66058407080c9017602e480186cb11ae06040c2887b02a215d42b287710a4603340d28259032e35740678d6284b336c40678da8834b39140678e4c832f01d402e81ab032e3b547568ecf07fe3e020cbc05d0816033c7c08eaa819f184457640cd9d4238946a38e991d12365c2008075068d02c68018fb30162372c0c28e9281633ecc0fd822502c21b2c05882611f9245941668f69019e06040c291df1b46355473d80cd1c21033e68182651b8502c601d80451e1603840648fb30d9602c46f48ded1b6e340c6f381870c2235ac41d835f0e0a1b02058cfb302c2400c36588d7030206142ba8da31aaa3aa471f81ab0fad00ee7d981fb044a0b7c80186cb0076103c8b282610162065c06788d7030a3aa41438e92832f065c1448d571d7e390c82681871b49065e7498e231a86061c1bb40b19eee07ec11291730b6e02c2067cded0512372a058c0451e163ddc02f81fb044a45cc2c3867301c2023a057c4ad0c9a030c20e408383f608947bb86731f66235c17480830319023e25680b505861934061808b88aa04a41f1854480773ddc0fd822522e600ec0479165082e400c7d98419084e0614045408f808a07ec7858f771f6608948b985870ce600ec7e48f690aca038405c90030d9604e41df88ff1dbe459420b808f051e0a247028d391cea386c73881a5032e07fa047c08b030e3d62045cea105063a0a01dc0b1015e01147858f771f6607ec11291730ae6058416f80e120061b2c130803b0116023c14380cf028a096472681871b0e15940748e3b043a04fa12cc6cb1f66011478580e103f6089416f8261028a3ddc2c386730ae602d402f8259030e03cc756835f05d2020c39683ef07f60d2456f425985be159412c904d02c6354410ec21d0db909660008d9f05e205ba0a2cecf1c92) (ReplayFast.packedGroup 6 0x220d0c01707a1060600b83ec8187005c061416f802e07ba089c0170225019e00b806682d7005c0d84169802e080a056c017015901c600b8070813f005c04f40d5802e03520b0c0170689051600b838a827f005c2c040d3802e034a09ec0170d1d042600b90388203005c25240f5802e18f2076c017021103ae00b901081d3005c30b40e7802e13b2070c01711b9036e00b823e81b3005c15540d7802e3c72067c0171fed033600b8f408197005c78f40c9802e3bea063c0171df902de00b80c68067005c01940b1802e1152057c3370676245a054c70d05f10276414892906822622047c31b144d023615d80f68117022c18e83071145022e18889fe81070c944554077813a2d52031c2e30521017e2f18f0e80bb04f46404017802e3ca4045401780ee018c00b805f00ba445c041405d80be005c031807700ba025c663808280bb023410a807700ba02dc2dd911a811b018c3de805f802e01dc02f91171025017e03b8c930852017c41740838ffe0c343e24017802e11ec041401780ee005c045805d016e085488d408b80c61f0c18c87e880c701dc0318f630107206c03b407b842a179431040798bc63ba202fc4ff00bd01de415830f0ffa082402e4075848e08ec7284065909e334a00bc5bb20d619fc00b86410ebd018e26a884680c313f434a40118256004202fc06500c60184119908c80bb017440283211055017603180610f9a08cc422832680b3400c0c4403d9cb208ec65c40398c92191432591430b49004627c8478801303cc23481ee800f1b9c49281ab0346343a002c4cd1e29000602f804503f63c2c1128fb3016a02ec7bb800101521654002837509da030c1d640058ce602d402f83b105760e040d8400183f601141128f0b1eee19cc2b98fb302c20b7c07080b9016a400c365805f000216342c9800900220aec7b480c30c9a3b7c00283e31eba03d41d0818707de001c1278dfb1d7a096c7694007800e373a002c1fb044a00440028fb2802300047bb858d03f608948ac805f008a07ec1128f0b016a3ddc0008593200616341d880110ce600e481582e900770d8c277403980be01140fd82251e1602d47bb80010b2603842c683b100223ecc339800f0ace1b2c1c884ed034e030c0c684d7039a3c62008c3930d19002602281fb044a3c2c05a84ad1f663ddc33980010b26163400483b1001e0b0c1bd83c0801f054422d4009895a19cc07080b500be0aec061864d1e2a022a002c1811eb100060fd8045044a3c2c7bb85731f66058407080c9017602e405a90030d96017c8b985870076159400084ad083e0fb4002805d0012003c0d280111b9236d4680861100ea12a42918de0802305bc0cb8f9f19fe33f439d852d06e1003e1fe82df0202120412d83a51f3e1cec008842b001e100a008c4ad0a4a1484696819721cd003e1b8842b1c420f546914009816a12b41f686730ae6058416f80bb017200246dc825b0022391a004c0b5095a0fb4339816105be032405d80b9001e0024008c5211072023a004c4ad0a8a002423f8b62801f0b7c29285290a4200266fa8ed11abe120420580751f29001602f804503f6089478580b5000212b47bb9173083e0fb407080bb0172001471e80090a4a14a42908eb88013011478580e1000a3aec02f8f77016a07ec11291730002107c25683ed017602e4004840d0a463ae2004c0451e163ddc7d981fb044a45cc000841f01c200146f38e3d038a1b2c6a9807500b200ec2c3867302c20b7c06490031f2a1c6441880770dd203a470781ed193636840d083b906b500160228f0b1eee07ec11291730002107c365900300760b7c07080c9000a340c6938d571a8601640e2852d0f3a0dc439d87371f261c64004816a800b01147858f771f6607ec11291730002107c8018565007603840028ddb07aa36dc6f6800f00ea14b4008861101d6209440785df0c5900460b08dcb1d1a06041ea8fdb1b25003e00281fb044a400c7bb91730aca16dc3b885630022071c00786111b96235c7424011800201147858f7700be02d40fd822522e6161c33980e1017602e46db82ed015d003e0028001008a1b2c0fd82251e163ddc8b9856501c214b40e3800f1bb6235c752400f87aa2d2c7878b7e800b01d400084ad008a07ec1128fb320063c2c7bb867322e6161c2b2803b02c20b7c0648059027200147218e231c66100430883d5007a10b47ec80d70e72074470186bd1c56023447f81a103960632002c05900ea000425680450d9607ec1128fb320063c2c7bb867322e6161c2b2803b02c20b7c06481c50a5a01e4007840906e63abc6d2803d01e60d7c1fc8c9b01da1bac3748e130d7a001404683b51d81003e36580451e1603240fd822505be3ecc0b0803b20063ddc8b9856500f2000429681c50272016403a8401106201dc38c86cd01ce003c35d86e90e6e1bec3ad8c9b034200441b88d92802307ec11290031eee45cc2b2801122ca098481a835f1d19004600084ad008a1b2c0fd822520063c2c7bb805f016a45cc2b28011043645dc1c6825680233ecc00084ad1eee07ec11291730b0e19cc0b090030d960efc1dc80831c0e032c706826507e1000601d80451e163ecc07080c920061b2c0588059002200e400081871aaa3a4c71f8ebf00ea07141af83d308023e34130826522ca39ea000c039002202c402286cb03f6)) (q (ReplayFast.packedGroup 6 0x159c3a98107088e16cc5ca89ab16ea2da45c68b4b067a121a053c54d0ce615dc2d587eb0ad2098c11180fc80b715dc22884c30482066c833854d072604f2005c0030336002c00185b3064a2332005c673014e0aec01280030aee16ac81282130432016c349870902020dfc8b9820b0c0e002c2a1405b8b66000c01280a700b616ac2a6856907123da4477810b16b626ac4998b750682112c5b484b110ca17545c6405ba04a132c0a8814b00b500960018025033507062f288188373153c2a881f08347038c1594035864a00d20cdc67922e216c45c340a5821a07e2012c5ab004a000c47780a4815f04fc03fc213043202c43844025815e153405385ab204a000c03f8f330ce603147ac80f3004904fe2a686730aee16ac15b839b072604fa0b5c0ed2049041e2bb85ab0ad21a4c0fd407f8ce601fc7b8808d127502be057854d0aee03b405340258bf2009207ec54d073609d2057d025014f000c052c31b0dfd01fe1d6893a8017104420a91728007000c2e586790e0e000c2ee85ab014a024c842807f0d1618dc834800b0c5203f410a816b07123c4c4008421014e041c343867903d2076c32c85d3089202bc43240a78cf219d4053416b814a177400180fd042e0854049807f20d216ac2b48679033606ba07ec0030b5617740058629014a024c03f868b0c6e41a43d98227210a15c42b587e307123c4c324880100a2108484a816b020e03f421c874308bd05ae3208679014f416c0d7400b800616ac049807f0bba10d4005860b0c55002e00184350876029433c87070b56024c03f90690bba1ecc113857701b2029c10a8f970a7a002c1428588801716ac0058568820f18dc258877a814f000c21a8577014a03642d5809300fe17743d982270ad6002e00581dd00d102962d5816b0a9e1d7c018801f014e19e438380a50006041c11381a3214e1abc2d888a1134e2d1c0448930834716ac0b5854f0ebe0e242ee80a7000619e438381070d161a1c32781a306ce1d5440084230b62269c5a391291261068e33c87070006041c2d585dd0692068a0b5c6790e0e000c08380a70bba15dc2d5816b0c9219042a8822703720704853862b08763ee417b41c18b56029c0b581c1073a157c02385ab000619e438381070aa2089c05941c18cf21c1c0018107014e16ac0b58385037217742a882270aee002c13681bd0c5217e43ab41bd887610d480f41b98bba01a20d1c2af0eaa10ec40040a7800619e438381070b56029a083c77103460de408341a38c7e15342ee85ab02d607040e1828d0c0209cc2df415382a605e20cdc5770b5601a40a48108831f19d43fa416b8bba1d7c7f1856a82ab0f9c13e4003800608241908786829700040c840698c9201a2094c46b0d2901a63208068824703242a780ec81ff084c0b5406984420bea00ac04f0325003e2a7828a800717742bb85ab0ce61dc431f854d00a600540a580150cf2177438387710c7e01a4007800300a615dc2d590851e72034c0d7400f80a6153433985770b56052c029854d0ce615dc2d58735073a135c1ba915100021eb4007818e80d3005433c80030ee218fc029854d0ce61c1c2bb85ab072a0e4426b812904c6039c111800100661464079870908b603fc03482591c9636bc70b81a3024501a63b8863f00a60e442bb86730b56153400a8263044600cc33c839509ae0004079845b031d005633c87710c7e014c2a685dd0b5600540aa891b00d105562d586730ee218fc02985dd0aee05440aa87eb08a2131c47480e7037a078483f4155802a01fe2d587710c7e014c2ee839d210a041a001c7710c7e014c2a686730bba15dc2d5800300fe052e3f5813f84c6088c13a407f80fe1dc431f80530ce617742bb85ab073a421479c837522a21c2406982e920ca06e203fc7710c7e014c2a686730aee16ac1c88263044600cc0798f59043601fc1f4906a80071dc431f80530a9a1c1c2ee85770b56005400180690fd6114409e40698ce60e7484284df048601a41d481550941000e3b8863f00a619cc2ee85770b5604fc111800100061fac0a58032800718fc33985770ee2014c2d5813f0a9a09dc2ee839d210a0ea4847819b214e01fc15687ad0005066e0cd851e802b15dc3b8863f00a60e44073854d0b5619cc38485a1002a07fc17d40a78382177c053828c850f11242828305216e040c09c818885070d64298427f8e1a0bd213dc18d0322010c781405789a2015a13bc6010756167a012c02507b909d6058813c84cb425c3da425b8712327212ccf1b0fa20a8212bc34f016d08fe32582ed0955036e00f80da84670aec0ac80ef05b1087634985390c5107c609681f0840713dc101847308e20e3c089420389ee114c0588113072e11e2054c2c301520cc20e0c5df109505562cd81c102aa3eda0ffc647092e1d3a0fdc16f08ed0606161834923c2452a072c7c901ca054c0c041ad8bb606b20f8c119006507be16387ec83db039c32640af815e24a419f8a0883d709dc1b441d388ae05120e8c0f1025d01de03b8b3e8387177c0e141cd898609d20e3c4a30a85071611b85030a162d8a0b4d0fb02d242d20d8c56106260c7c44741ab861e0c94451416d861a2a7207ec3430015017607e816d00ba32141e783d51905069e18c830d13fd037613d827f01ba0ad20d2c12b0e2d028e07282da802f03740514009802e) (ReplayFast.packedGroup 6 0x5a4046c1ab087a04ea02fc011012e00940b4805f09f615941c88173024d017e008802502f215948128167004a00442b281a51e7205e4812815b002500460c7902500be025c012801102f206a40b48f59022a040c109806b05be000c66a824d04763a7c734808d1eed063e02f8025002205e40d4809702d2096c48380f5005e04f415781ab027704ec467405f804a00440bc81a90b5600f40128179012e0d9c1a1834d0466004c02f88ce82772dac54e812d027505e608e819282db1044149412d97262d342128b80812f009407c812d0bba16ec196845d012d04b6383802481f3047407c40c1857a24740e190ae81473b3403fc8cd117e10944634007800e08c40f4405f919623348e188d0804b028c7a882ab004a3ca201ec1ab00be233a012c0a3007a172c012403d807a028c01284f102f100f6051802509e21c7c08c803d20ce114c48380c8807b030405181dd00fe0094278871f08ce133c03182d51ef2084c01e86950aba14d202fc1ab02d900f63e7802504be028c278805f1ea2096c38f812d0a9a193401e8597127e0e1c0c781210a0d00f625d803c83bb01fc051802509e21c7c23384cf05aa1c247bb81a38c06052e14484e905ca3362060c7cf046d01fe051802509e201fa058c8e311da142c482407f8ac61a52031c27306d500960128f2880bb1094060402580fe028c012906b08de3d72012c06301463d4402e84dd0049018e02e807f0b6a3ddc0518f5109ba018c28c81c500c9017603f90a100fe028c058867f0c8a190416c846d0ebd00f601e8b4900ba232a058c5bb00ff052c05180b100fe16f4012805304260e4c145402583ba04b41098025051502c60a5807f0f9e028c340864505b204b43428641054a0a4c1d982130ac61594058414b8146052c23581798ace1a520a5c219042601fc0518f510f9e137415283b3052605e433f91590c86190432a814b03460edc1c3828b920e063a0d1c28905160c341448a97153e2a4454c81a315290a2e46388cb11a2230c46481a38a0a1f820bcc21904260a942b1855901630dac1398121031e02c41c38299078d01fe1b587cf0146048403f805304260e4c0c7407f81461f3c09081790516077403f812d042602c479d4121816a0aca03fc28b01461f3c3f9827303ba04b47a881a304260b5408c857300fe0b9c03181210a320714427407f9ef20acc05a807e8517028c7a891db09b90a2614a828883bb1c5c23a41d999ae08ec7354197845e32ca090ccc1199e33140cb8c8681470a2c09090690145059e467830f1145048609081dd0516076416b864902cd07660ec80f981f20d9a0ecc36705c6076485742e3851641a418e41dd82423ca41b581dd1eb20b6416082e306cd0776145862305520be40888311060e060c1b3834903b90c7616a8f3482df19342a7816e86230b5414582a91e690c1e1b3819109ae0764397869485f316ec14542f1a2020bc217bc8fb0bb22212179c21502ad0ba632488ea801b192400642e3937e0162145c2e30516028a090d10102410b8e17182f302430b7409082e885e74404171c2e31e510abe21e90f701c107760ee82af06c50b8e10a836b06ce03e479982b305aa02e417180f8811b01ec339808d0566434c8b942f185ba010c174c78b1e150b9e2c780f787023c9c07b408d857602341c08f2685bf2dac5ae8b97217e2e02157c191021a45ea01ec03d055e08f416f403d84a608ec01e8e6d0b86398a172c23b1cd908de0d1836a838b071411b82e7170503e616c80f903110b8e8578334852b3f8414a42df921e32ba15bc05100a60b72157cccd1972170c66c42ab9f6a3ecc16e42a58176446a0bcc6490aa605e214ac94117290a4e172836a852316a447f8f79223d03060608618851f0b5c16c804f1e210a362ca82fa8517427c10a826384c60b72144d1751721068608480e7226903a61ab8614813f210c10b81a080e3448c10a80710242044404f839101d101c610a85e705b601c4324857c80e3085489182db00e2192441f41e78a9617d40f342818ba6245213bc6cb207a0a02101c4e70cce080a070c13d0192038213ac5e30b4e237a037c06f05b1099e7949061041a099a074c0e905ad07462d385708147028c15e8f291eba247410c81d0837320f427381b911ed003e2a6800e847f191411f40878ba2021a070c13d01c109b61bc8328827b153c09e40f985d603e2011c5f50045021e2d88086813f448c04f40f581ea049a131c0512019096e2e3881502b509662a685cc834b04ac0d283c884971d0c12d42458c9219143258387127e16a20bcc55502f1090633c84ad089e19940d44125824a1c5c408406f8c96092c15f81f100de03a2110c4232149082e22981f08147084c05141ff86ce07768bd81dd032107ee0c980ef032107e620a860682ab17840aa824483d3229c46d85791c01076e0f08366824f0b5c16e812701d1070e12f81c281470afc05141c3869641820cdc3e30a85016e2a6805a831f03a40bcc1f105b1052e0a58b8d0baa26aa0a5c5d10bb226a203fc2bb00fd04fe8b788cc827b0e44481410781e604ba07ec54d22a20dd413140af8c9205e2053c459031d016e1ca8902804b153c2298f3a801723ec2ea88868007000c0cd8003004a002c02d8577014e0aec05740a78006002c012805b014e17942f1854d0ce6193c09f86ff1ee2)))) (q (q (q (ReplayFast.packedGroup 6 0x28bc18c88ce837706ec18c83131159074e0e98319062622c20e9ca11063e22520e6d0b706b23d6a082c4af020907262628a2683872c541898a5a82f705ec16890be837b2a041898b3a820b04141aa835c8377283418f88908373068c18f88988357224c18f8a0e834b13ac44f831f143905ee282866102f5068e45a831914290686516831315d9066e7bb87148333066418f831310f9066642a8966807b00f421e418f8cbe19845ec407380e61dac2e4417f80ea32920bcc2c70fdd03a63bf87b501d105ce167826882df099412841698ec21ed40b4416d8cbe17c43c781fd220d05a628282830d3d03a62f880e8820b1984282868706160412074c0e9236103be43780ef0e29059e11182d282c30c9418d889882b70d240544159818a182a078c09b09f6424c0dd80f10f5d055e282894282ab0c6c447414b86361efa0a2c0890776356a053c02f014d048e2aa812280d31534034413f8552055208dc6610459008e32f802281c3038408885c0812b025408d40af8c8e02ba09dc39b07260682097cccf048e3952088c209022104ae32085ac82470b1410241218e0e16f208fd06b0b7904762fc914b21e6477c17a4119863627fa088c0e106360c3c4ff4107861e259207cc20f1a61037687980dc810f0c9419088b7116a021c45c40e1a04a038207ac321064a22f2005c00b0ba20bda063c5e3018d035614d8b3905360352072c91d011a3b7a071cafd166a0eec58f40e1801e1a5a06fc30915a5035614e8998819b08a48c188f08193133c7b340c78ade03061bd8fee814b09fc1984099a28a0c5204bc91d215e023612f890a80df3ccc037405581320152037c32f12160d42031c4210a45017e47e89010bda241202cc2fd200610ec317403da34a0fd2008c6871db5003e178803d001e004409b8706802300f48128215001e00f47ac81150022409402c8122807b241c00780f50a9e00440638f5f057a1934336803c804f198c10f8022801f0dac02f800f0022009c03184cb0b05018e33a82bb00d63d648128107051e0bec2a68f76804f130c27881cd004e0fac34a405f86d6017c48382ad001e00441b38063099606440de901f0a2a1512031c011001e445c01e405f9eba3ca47bc8907001e004416a804f00be445c2de81a2804f130c27880a4801f0044007866d0cfe081c7b180270aca098a013c00f0022241c06380270bc619b433f87e70ab20af4326400f8412003a02cc12106d5003e1b58063011a009c483800f2156016416e82d904e6038c04b83ee80b3003c03182a9004e177c046895300b201bc04bc627027a40a2037d0ab07de159404b405980c6023448380270bbe0b5c32480e30add003e03182a9120e0234037801107560334086800f05ba0b6402c8366801f018c1548907011a0044338806f004e254c007801107520eac338890705ae192c32480e32286037c31381c9023d018e0468027018205b406490ab00c60dd41d782150549018e03183ee819316f448382d70c92038c48140c1920e023400883a9023a0234037802700220304338800e81830b5c0718274811b0dac7ae808d05523ca410980c0801f0b54063816f0c9a044407784df001d0236483808d0b7a009c06a80c905b10356483808d0b7a009c07081110079032616080e0811b0044338806f0192035416c82d7009e3de4046802d040203e42d2861d06d503560088671007219241b583670c3a0a42064c01100de3ca406482d9009e084c04640c99e520b0406480390aca3de4122408d8ce20b5406a81450222137c0bf406f804e241c0378027011a241c27b8ff90b7a0464070408d802206e40958c8c804f004404690251eb201ac15d8675004e3d8c1039159020e0a3c17d85871eed009e008808d0cea0aec0358f59204a009c1c080e5025e10c434d84df020e0a3c78b412f802202347ac806b004e039433a812f0576041c147828c81cb0aec89a81190471009e046806b1eb2409400880e50862009c046902500223d6408c890702450396008808d00d63d64072812f8692422a072c02701a70aec12c4027825e009c07240b38276091c11d8e4e811b023479480110cda19fc103856300c102361b5813f01a602cc1158215011a18242de814a816716f4059413f827e3d720a0c749047607a209fc36b01a600442a68f29009e0b5410982150242009209dcca3045e32c2059c2d701660afc112412b85aa0962093c3a90071039615d84df01c9047616e82d90582032207cc67102c216a202cc1e100b2137c1fb40d386d6034c79482bd1eba0314857916a81c70adc0a040d386ce0dac156890701d502ee2748ed6814b151c2a080e30c4a104c22040a3a12a0854174409786ea3c4c1d78629011b02ec15940658a2e14540664007800e1d2202fc2130a9a00963bb81d3006500460129103002100960088025023a3ed2008c025012e004427a836b1e52085411b819b0565004601280f900220cb426c4011804a05e400881571ece1a040b4825b0c8a0b6409581991ef23c8400982a100c9004604b80250022017c27d8169072205cc07a405f80be00440128179012e06940d48f39024e014c10a8567073a421422e802b087a023406980a5002604fc05140a5814a0562046c0250022069404b812702f206a42b3845d1e72056c0464127802200940d28f3902f206a404b902502b6) (ReplayFast.packedGroup 6 0x17c482407581ea0c843d888af0a1622c202fc0b100bd016e001802d05760084077822303c6136c20280db03e100b600182bb005a3da48128f59022a066c337870700b6000c016801d1ed2021c07a405b800600b47b4902505763d6408a819b0cde1c1c001802d1ed2409415d8f59022a066c33784050352000c0168f69204a0aec7ac8115033619bc00e8035080a035415884db0b7a016a034cb81172e2dac0e68b5c805b000c010802d042600d415d809680cf00f418f88ce80b713a474f403d81062bba01ac215204900b6812800280433d64001401d801e000e00e8177000600742f2845d003a008488b811d035d008601091590059008601085b7005b02940d74021803a000c0108675222e06bc01687b302ad00b688b802c8043000c2f2801d004245640d79069216606a426d80350c0602ea010c003004206bc016d0690b790076016801d00d20344277401d800600f43d98069035e41a401685e5003a019c2a6856900b6168409d812e80b717942a6856900b603c2033c03d00061ecc03481af20d200b4095806709be12f40538033027a10f403b84e91d9900f60018069035e00b42f2801d0e0e16f42a680750b4e085c7d9803d087a01dc03f84df097a168466781331b5205d402a407f800600742f2802d00d206bc38380750b4e085c01e80ad0b7a153427c809f022e00cc1d487a9004a19d403f85a908360f1a03fc04b047d01de03f8325025900f604d84fb103e00f415380c880eb01a400e80030e0e16f42a6802d00ea168409d8735025d01d62f28ef880d300b47b1802080c318c45164021804206c2016c20909de078c10484ef22b20074090866f0d0204dc03083430b56065c10480030bca007425684d300ea01a414b916d056a3864048802d039101a6001801d032e01d403085e500d21b2c0c3827d065606da034c66f032e000c056801d044e07bc03b85e5012a09c40d982eb00d242a204ac66f015a089c2f2827d05860cac87c82fa80ef17942b780af0212061404a40758006065c26981370cde08242f285570aca03740f782c3018101a60da818880c30074090800300c219bc8c580ad044d01860cb8209000617942b282771ece04dc2f280dd0eea01d202ec5f102dd01560aa88ce805b00b45ca81c500aa2d3a016c02d050e2da40e28b4100ab175c02e402d9626063c03b87c0803b082400e813709dd007600e82c500061ecc104802d00aa06bc0b385bc80ab0b143d982110bca16dc06e825d07bd00b6001801d042200b412e8122805b007400187b30b7a19bc3408003003a1ecc2de80ad0aa200b40f68734805b000c00e87b3058a08442a8802d0cce16f433780c6803b0074339820900aa1f7c2774055841201540cb84cd09dd015600e867300aa1f7c0b6405580aa00740f184d680ab065c104831709dd00760cb820900061794034801d0cea054435980af058e0c8c2778151099a063200ec20909de000c0cb806900c23d9c8ac81970cde03f400180690bca015441f856f021e04d400e818900020b0c17d401d8412065c337800300d2015441f810f026a179407e856f095a04e40a6818505860c9c3f884471dbe0cc419a8343003a09c41f784230392044c0e1811b0379044e0a0893702a60c14103894480ab03f42a780af0ab205240c2818300aa00ca07ec3910732043a034c5e5062e16f407e87eb0066044c0a48069031a04a42b440618bca0182097c4df097a19d400185e51e7204bc10b8565205600cc84283a904860bb42534035839e00d40b085f10ea1055e11385ac81cf191c2a780e6825f10f42f280e104ee04b409741538a06055a095c5bd0f66179410b856b044e04aa087c033044e07ba073c67501ce054c01940678bca16f43d987eb01fa00cc113806681fb179410b839b03a103261a48362815b17942a882110add019e33a81788007000c10485c080070324104800301fa445c1de855b035e056c38384cb02a2019c7aa80d504de160c3cc818d0e0614242ec80430896040c08781090f4a1d1c2318389015a15bc2d5822103ad03f600180fd02ef20e40b6c20909dd03f610481af034a0664337867f026e16ac2db826b01fa05b40bb850b03a505de0d58319062622ba0b6c5f10bb247643dc86ad033903261048003019220e427741439f8e1d5429140c9886606bc0d281990cde19fc06481370d0e16ac2db81bb04d61764462877f02fe03f60d183130371017e02f8142811f152c0df400382da13bc001808f064a03440aa408f82da13bc00180d103b9000e07e8177011e196c00184b50cf61e5477090ad0e9905de18d8a2281fb05b45c089ad145e2dac329833d034203f45c48177172e14145c785f50baa00420d0c16d135a28bc19e820f0ca6042c5c9829d0bb23bbc12a85f881fb19cc3b885b50c7e03f402984e082b7056c4ba416d841205b409b81a082db078c085820903d608141008229062628c44b48a290bb216bc0b6422982162bc44c48ae90bb216bc2f890f50339089628282078a5e42e48ec4205862e065e10481b0803b089c177801d005a1f4a03ac1c500e905fe14e83c280eb05fc03a8196840319443298a2083db19bc1cd8465072607b20fec2351d4507a659c831f120103be33980ee83030d9c15680d682b70c4c4cc411d869204743398180814b0b0c0ad85f9069219cc87980a483bb)) (q (ReplayFast.packedGroup 6 0x7d400c802900fe0384016800f22ad01fe42d886d0bea218a02ec05d002d00f62f485dd010e18a42da807f008201b401e408780fe14e431240838a7242a47e3406d8b760f8402bc21d0c4900de2ee869509e20aa4049805700da0b2401b82fe80af177431485b5055a0aa4007869509e214dc1a4867702ca097c02b8f0b007e006c32487d480af07fc037404181c219e402b82150081015e01680e12006177402a8629019e14ec0ef819100010156070800f0bba1174156900300ae076c070853709e206543a980b70a2a000c33c815f00a9015e0708627001e1d4c2ee845d2006000c0458057032a071a03fc5e900f3177403ac62b0c5a14e42da85bb023d01c600188a480db0cbc19982cb0e5d01ae2bb87e50fba218c41b814510a1017622280030a1a0c2410f8b3501c6008a02ac17103160152024c36b09dd010615484ee802f000c54e4001800601ac451806b00ba21cc000807900d622fa000c00100d601ec024906900090006035888100821a1c000820d00d60c0c00b867f06c2223a00bc07100d600d4007889c800302241e6801700010106184830300d6000c44f800f028d005e02e8003008201b400b8c7118d208f41298f791e623192036cc6b108231ca020c24f049a31c40208c66800302241e6805d035a0a5c127824d046a01b400080411082329a000cd3300023222036c50700da34da038c679006a003c33c806f80d60152030c00f00c101ae030800f0006069a030c00301f50126001804880bb1e8c00240518456141a024c27900e900c616a9176805f08543f180a300a2454a006c7070382012482a800c804b00bc0128b2e805f003c53a800306062b4a012c00301bd004e007802c802300bc01884610025002e015812700490016002800f001601ac0058005001e01a2005d1db000a003c001801113fe002c2d5807f145201845138a310be2017404189691dd60dac50f8297205d0176007805d0f010186002800f0022000c0d3888f1ec601dc4ff807f001e28a451881310f6e01763b4817d1455004600880771ec60082008d1db0021007600183031529004603f800b06060c642d580030216228c54b8a9f0be200443da87b90d5a020c4bc85e500ba007454a90c1216601e44938a8f151a0cfc2eb88c4803b17c40558a8d003a080c547405d8be213542698a95151e02ac00e4011a3b2142c549400b8022002c010c00306320c0c451401180160014007800313fe0c34447400b800a19fc33680770c821a142568f4b001e01fc1b290c3001628c45148a21144e17c4112816f127a0182005d0c306ca19fc33680770c821a142568f4b000601fc00585e50ad20e240088c9d0e823b841818a9f152e04c454a401180060c0c547400b800a003c1b28201218619fc33680770caa3d2c03f800b16be2d5c5aa899f0be214142ec833d0021002e00783650402430c33f866d00ee190434284ad1e96002c01085cf0bb215a44d389a507120172010cf4b0cfe19b403b90c3001e0d94100800b004205ec5bd40218cfe19b403b8f4b0caa430c00783650402002c2f8817b134a0cf4037400b8892000c54f8b8b135e0ae42ec833d10662e42002c0050016000c18983031509002e5048003061227fa002c003010e2a7c0018087011a2a5407d807f150a1a5c54e802112f2002c2ec85ab0b5e2a5c3f9800509a601dc5478651020900860018a9500fe179484f8071042a09dc21e8a8d0e360334048400b8006021c0468a95150a01fc15180fb0d2e2a74085897905620ce42ec8021152e1fcc2db84ad099a31d400580768043176419c85f10cbe0082046c003010e2a1403f82a301f61a5c54e84d507b62a7c34286450caa19ac2d58fbb152e0bcc04e85f112f21764010c17301d20d0c01040878612000c07d869715de01fc0438ae7011a26242f2909f00e2085456f843d0e36033413b8091884a02ca046c0030d2e2bbc07d8091099a01dc334808d23b62ba2046c08d15e10246001869715de2bc433187f315d202362f885af15e20a742ec8261000603ec041877f0efa1c04770869d06863d7c04e8266810f000c34b8aef01f6042c26a91db15e21a143408ae90b5619142f88fbb05e6262404e80830bb21dfc462812515c1020e2ec819c80ff000c54d807f15da003c1818a2c80ff01fc1808a2c80ff003c576800306122a6a037c1c5002100e67b88039001e01ba03bc0771446000c1818a9080ef000c0078ae306122a4203ac88b06122232035c31b00b7000c02d4069945e0c3c02fc00313fd016e54e8303145d00fe2ee803f0ade1abc81e862c807f3e64801862c807b2e245cb85f5171d00d60018532805b000c34b40218e02099a00ec4490cbe1414257825102de0f943da87b70f761d0c3a58763217a1214298803f02c60e7c1eb4013811a067c48e400da12a085400640039222000a005c76502d1000e009800b000615340b540138006002c812806b0426039c076400b805a000c15d800b0ee21c2413682d88017000c016802100160aec3848f690396409415d80351e69002e01686730a9a000c15d802101de088c0059025009e016c0f18103003a1c2407980f7041609b48b9856903f22394349803d0a7e0c84034400b80060aec016802101de16ac02d822303c63ed401a801d0ce61c2410581a9123a02a43868343002601d400581e901aa) (ReplayFast.packedGroup 5 0x6c00385dd0ae2013c1b3800d0996002c0c48003137d005600684d5000e17742b8821909dd001e2ee845d001a13542a6809300a60384026854f09a2205c2a8800b0312477c1138007126900360068009003e1504278800b012600541c2881703250056006800b002900ae3b6856a801b024c2ee80090a8213c427a800b001a15a4342802b002617740068569071200242a084f1012613d42a2842300160ef4015802f16ba24d45a689ad0ca244a2015c28503250036004854109ea024c27885dd0fc6002c320854f0aa21a0c0fd8193006645dc009882c8017002404985dd00160034015856b070a1924320804703e640aa015c5dd001a0114801862f08763c2a006c5dd0b6a00347cb900301310036006861b1e0600fc021864905b616ec006862700910036004800b0a8a061c16e85bb01c2016a005c5dd001616d481980728017002404985dd00b215ac1c2854f008e3ff40fb839c8013002c00485372151002601b80350126078400590650172002400684ee8013012c01b80350b6a0564004802b007a024c27f8627008201542a340358012012c2da8037005600f427f80930bba018c01a804100ae015627883d900a9015e661800a80ab00945c78b4d011e2dda025c0090056177402580370016177406281e120ca015c02e8055100101760f0800b20ca020a02bc00b03c2419401b85dd0c56056402ac8ef09dd00de2dd80090056177402591db02b201b4315400b8012177401b800b0b76015433e81430a7618ba02ac00b0b7600dc004802b0bba050c02581590c5500d60318fe50c59002e01b800b001200ac2ee803502860154025862f03be14ec13d4055812616ac2da805c806f00242ee805700aa16ec1b381e11fca00dc3164057801200ac1f180d706cd002e005802d00ab177483585390c5e0874015818080970f8c7f280ca801700b42da80090056015403c815900c5002601585150096002400580650c1601e2005c0930056012c004851503ea177400588010b56015c3ab804100bb0174012405780161774316802b0096002428a860a8017177478440098ce21dc42a6863f0b6a024c2ee800b221a1fac004400b80a615341ce90850e6a3dc4348800a8097145428b85dd01b2012c21d8fd70131012e28a8517016d00ae049804b00ae07d403f802b224613ba015c0930096015c0fa807f0e0e17742d1802b0ff601d2015c07d0056006401485b50c7e1dc4035821b073a034c34b407f8e0e02d4040813f00fa0064014800f04360444428883710c61fe43ee80f90fc9015e05f80bd0a4500f601e80bd017e148c01e85e90bba01d42f485dd00fe16d402b862880ff))) (q (q (ReplayFast.packedGroup 4 0x92c3af4001800e00b4000800f14560c6c00340018002024c00385b50b560024006800b00220d0419f80030b8241a408340118d12000c0a58085050100263d18001000e03842ac85bb001217742568545086a10ec3138013001e085410c8213120e0af434b801101ca025c06180ff0481004e00a801300750056014801910b2086a009c0eb04ae1a5a006c013000d002e00085bb0e0e024c2da85ab1256174c49b892d12620eec011821f0006249a003c0010b76001c2da80250b56002c0018b8f0ba62ddc1dd80271539002e00380010b7616d401285ab01262f2c005800f15fa005c2fa81e703aa18ca005c5cb012600042dd8ba10ca22ecc22585b5004a001c5e585f50a96197c1de85ab147e000c554821f05721a92003c0010b76001c00780030a19001e00085bb00e22a0a000c00100060034268809309aa177400386410ad615a4015839d002a0dd400584ef005e00e2005c007001a132c26a8676800f024c2ee800d09a2001c2b5856900560e740058015801e41a47b8400b8bba001c2b48093001a134479c856b210a132c26a800b0c9a1c1c018818909de024c2ee85691e7200bc15d8923021a057a003c00d09a2024c2ee80070fc6154400a80070aa2153c016800d09aa139400684d5105a04045174015801e41a410d4007802a) (ReplayFast.packedGroup 3 0x1dc282800c8027001c02f400d80063d342dd868504561dd4009400b8016003400a831b00d10056005800d00b5002e00c800b002a133400cc05b061e000c08c40158006006408c801500b5006600a8303061e28ba00ac015000613543ba801900260794181890d0a06142c55c4013803608f411780131cad006e735824904a6093c7288cb32006396a00ccf4b000608aa00ac0190606289400780150033000c549401586122b92009c1d91cd6400c0fe401180de003c033400d8d0a002e2dd80048013003c4474007859a000c00280010bba0c6c181805b004200742dd86850cfe21ac1b28a9f095a190403b8a8f0142)) (q (ReplayFast.packedGroup 2 0x21ac0068af1053e2b9a001c0070002004c187830d0612000c008814f11663d342dd867f045601ec320866d117a1d7c45791490a0a01443aa8fc702ba0d4429082e0800f004c18680070012003c0054013802a005c1908003150a003c00940158032000c54f8015000900660308012802b00042dd8a9510d6) (ReplayFast.packedGroup 0 0x500260c24000830f000e2bba000c003000e000400983090b76))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26726 : (runProg 6 (evenMask 217) (s26726,get4 s26726 0) p26726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26726 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4338 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),Z5316,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R (R Z5785 u117 117) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2857,(R Z7294 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4772 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5416 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2198,Z6723,Z2198,Z2198⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7681,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z436,Z4901,Z436,Z436⟩,⟨(R u28 Z1395 28),(R Z5609 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2402,Z6909,Z2402,Z2402⟩,Z3528⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨(R u65 Z1701 65),(R (R Z5691 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2634,(R Z7077 u80 80),Z2634,Z2634⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4495 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5353 u36 36) u100 100),Z943,Z943⟩,⟨(R u71 Z2023 71),(R Z5815 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2916,(R Z7436 u80 80),Z2916,Z2916⟩⟩,⟨⟨Z296,Z4800,Z296,Z296⟩,⟨Z1198,Z5454,Z1198,Z1198⟩,⟨Z2236,Z6793,Z2236,Z2236⟩,⟨(R Z3235 u64 64),Z7729,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z480,Z4949,Z480,Z480⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z5631 u109 109) u127 127),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨(R Z2452 u127 127),(R Z6933 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3642⟩,⟨⟨Z652,(R (R Z5249 u36 36) u100 100),Z652,Z652⟩,⟨(R Z1787 u36 36),Z5715,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2661,Z7153,Z2661,Z2661⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4575 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5372 u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z2079 u100 100),(R Z5843 u117 117),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u121 Z2955 121),(R Z7471 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4839 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1271 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2261,Z6859,Z2261,Z2261⟩,⟨Z3378,Z7831,Z3378,Z3378⟩⟩,⟨⟨Z515,(R Z5020 u127 127),Z515,Z515⟩,⟨(R u62 Z1520 62),(R (R Z5654 u36 36) u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6984,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3707⟩,⟨⟨Z705,(R Z5267 u127 127),Z705,Z705⟩,⟨Z1894,(R Z5743 u117 117),Z1894,Z1894⟩,⟨Z2731,Z7227,Z2731,Z2731⟩,Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5392 u109 109),Z1076,Z1076⟩,⟨(R Z2159 u46 46),(R (R Z5871 u117 117) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3030 57),Z7615,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4869,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1346 28),(R (R Z5588 u36 36) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2306,Z6887,Z2306,Z2306⟩,Z3443⟩,⟨⟨Z546,Z5054,Z546,Z546⟩,⟨(R Z1630 u64 64),(R (R (R Z5672 u36 36) u100 100) u109 109),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u114 Z2598 114),Z7030,(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3759⟩,⟨⟨(R u71 Z751 71),(R (R Z5291 u109 109) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1954,(R Z5763 u109 109),Z1954,Z1954⟩,⟨(R u126 Z2813 126),Z7269,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4438 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R (R Z5340 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1995 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u127 127),Z7346,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z267,(R Z4783 u127 127),Z267,Z267⟩,⟨(R u7 Z1139 7),Z5441,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2216,Z6729,Z2216,Z2216⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7701,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z456,Z4924,Z456,Z456⟩,⟨(R u28 (R u20 Z1399 20) 28),Z5614,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2411,Z6913,Z2411,Z2411⟩,Z3570⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5235 u36 36) u100 100),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1712,(R (R Z5700 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2644,Z7107,Z2644,Z2644⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4504 u36 36) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R Z5358 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2050,(R Z5820 u109 109),Z2050,Z2050⟩,⟨(R Z2925 u128 128),(R Z7453 u80 80),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4812 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1223,Z5462,Z1223,Z1223⟩,⟨Z2240,Z6806,Z2240,Z2240⟩,⟨Z3328,Z7778,Z3328,Z3328⟩⟩,⟨⟨Z484,(R (R Z4979 u36 36) u100 100),Z484,Z484⟩,⟨(R u93 Z1485 93),Z5636,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2461,(R Z6941 u80 80),Z2461,Z2461⟩,Z3649⟩,⟨⟨Z658,(R (R (R Z5254 u36 36) u100 100) u117 117),Z658,Z658⟩,⟨Z1805,(R Z5724 u127 127),Z1805,Z1805⟩,⟨Z2665,Z7163,Z2665,Z2665⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4619 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 (R u20 Z985 20) 28),Z5377,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u57 Z2086 57),(R Z5847 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z7482 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R Z4844 u36 36) u100 100),Z334,Z334⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5490 u117 117),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2274,Z6868,Z2274,Z2274⟩,⟨Z3385,Z7839,Z3385,Z3385⟩⟩,⟨⟨Z522,(R Z5031 u109 109),Z522,Z522⟩,⟨(R u93 Z1580 93),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2507,Z6990,Z2507,Z2507⟩,Z3716⟩,⟨⟨(R u7 Z714 7),(R Z5273 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5747 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2743,Z7240,Z2743,Z2743⟩,Z4022⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4727 u127 127),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1101,(R (R Z5396 u109 109) u127 127),Z1101,Z1101⟩,⟨Z2171,Z6045,Z2171,Z2171⟩,⟨(R u57 Z3034 57),Z7628,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4879 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,(R (R Z5593 u36 36) u100 100),Z1378,Z1378⟩,⟨(R Z2318 u46 46),Z6892,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3469⟩,⟨⟨(R u28 Z552 28),(R (R Z5196 u36 36) u100 100),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5677 u36 36) u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R u114 Z2607 114) u122 122),Z7042,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3787⟩,⟨⟨Z777,Z5296,Z777,Z777⟩,⟨Z1961,(R (R Z5767 u109 109) u127 127),Z1961,Z1961⟩,⟨Z2825,Z7274,Z2825,Z2825⟩,(R (R Z4266 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4474 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 Z897 114),(R Z5344 u109 109),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u71 Z2010 71),Z5797,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,Z7379,Z2888,Z2888⟩⟩,⟨⟨Z288,Z4789,Z288,Z288⟩,⟨(R u7 Z1146 7),(R (R Z5445 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z6744,Z2222,Z2222⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7713,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z469,Z4935,Z469,Z469⟩,⟨(R u28 Z1404 28),Z5618,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2423,Z6919,Z2423,Z2423⟩,Z3611⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5240,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u114 Z1744 114),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2649,Z7120,Z2649,Z2649⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4526,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5362 u36 36) u100 100) u127 127),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2058,(R Z5829 u109 109),Z2058,Z2058⟩,⟨(R u57 Z2935 57),(R Z7460 u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4830 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5468,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2245,Z6813,Z2245,Z2245⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨Z489,(R (R Z4997 u36 36) u100 100),Z489,Z489⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5646 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6953,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3670⟩,⟨⟨Z685,Z5258,Z685,Z685⟩,⟨(R Z1815 u100 100),(R Z5729 u109 109),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2675 20),Z7169,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4644 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z989 20),(R Z5381 u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2112 121),(R Z5851 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7498,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4848 u36 36) u100 100) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1300 28),(R Z5499 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2281,Z6875,Z2281,Z2281⟩,⟨Z3415,Z7847,Z3415,Z3415⟩⟩,⟨⟨Z529,(R Z5038 u117 117),Z529,Z529⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5663 u36 36) u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7015,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3735⟩,⟨⟨(R u7 Z722 7),(R Z5277 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1928,(R Z5751 u127 127),Z1928,Z1928⟩,⟨(R u62 Z2774 62),Z7247,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4738,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1108,(R Z5402 u127 127),Z1108,Z1108⟩,⟨(R Z2183 u122 122),Z6093,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z3058 121),Z7635,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,(R (R (R Z5597 u36 36) u100 100) u127 127),Z1385,Z1385⟩,⟨(R u126 Z2386 126),Z6896,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨(R u28 Z556 28),Z5201,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u114 Z2612 114) u122 122),Z7054,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3805⟩,⟨⟨Z784,(R Z5306 u127 127),Z784,Z784⟩,⟨Z1973,Z5772,Z1973,Z1973⟩,⟨Z2830,Z7282,Z2830,Z2830⟩,Z4287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u114 Z910 114),Z5349,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u71 Z2018 71),Z5808,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2904 u64 64),(R Z7419 u80 80),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z292,Z4794,Z292,Z292⟩,⟨(R u20 Z1189 20),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2232,Z6761,Z2232,Z2232⟩,⟨Z3231,Z7723,Z3231,Z3231⟩⟩,⟨⟨Z476,Z4942,Z476,Z476⟩,⟨(R u28 (R u20 Z1408 20) 28),(R Z5625 u109 109),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6928,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R Z625 u29 29),Z5245,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u114 Z1757 114),(R Z5709 u109 109),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2657,Z7127,Z2657,Z2657⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4550 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z977 20),Z5366,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2071,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7465 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4835,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5474,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2252,Z6827,Z2252,Z2252⟩,⟨Z3359,Z7824,Z3359,Z3359⟩⟩,⟨⟨Z493,(R Z5013 u109 109),Z493,Z493⟩,⟨(R u62 Z1515 62),Z5650,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2482,Z6971,Z2482,Z2482⟩,Z3690⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5263,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1873,(R Z5734 u117 117),Z1873,Z1873⟩,⟨Z2697,(R Z7197 u80 80),Z2697,Z2697⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5386 u117 117),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z5866,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7576,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4860 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5505 u117 117) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2290 u100 100),Z6883,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3427⟩,⟨⟨Z541,(R Z5050 u127 127),Z541,Z541⟩,⟨(R u28 Z1612 28),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u114 Z2590 114),Z7022,(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3754⟩,⟨⟨(R u71 Z745 71),(R Z5287 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1948 u46 46),Z5756,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u62 Z2787 62),Z7264,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4749,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5412 u117 117),Z1121,Z1121⟩,⟨(R Z2188 u122 122),Z6715,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3071,Z7668,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z427 65),(R Z4894 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),Z5603,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2393 126),Z6900,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3522⟩,⟨⟨(R u28 Z563 28),(R (R Z5210 u36 36) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,(R Z7071 u80 80),Z2620,Z2620⟩,Z3824⟩,⟨⟨(R u1 Z828 1),Z5310,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1977,Z5781,Z1977,Z1977⟩,⟨Z2839,Z7287,Z2839,Z2839⟩,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5319 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z5787 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z7300 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4773,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5417 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R (R Z3121 u92 92) u122 122),Z7684,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z440,(R Z4902 u127 127),Z440,Z440⟩,⟨(R u28 (R u20 Z1396 20) 28),Z5610,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2404,Z6910,Z2404,Z2404⟩,Z3531⟩,⟨⟨Z576,(R Z5218 u117 117),Z576,Z576⟩,⟨(R u65 Z1703 65),(R (R (R Z5692 u36 36) u100 100) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7078 u80 80),Z2635,Z2635⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,(R (R Z5354 u36 36) u100 100),Z958,Z958⟩,⟨Z2030,(R Z5816 u127 127),Z2030,Z2030⟩,⟨Z2917,(R Z7437 u80 80),Z2917,Z2917⟩⟩,⟨⟨Z297,(R (R Z4801 u36 36) u100 100),Z297,Z297⟩,⟨(R u20 Z1200 20),Z5457,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2237,Z6801,Z2237,Z2237⟩,⟨Z3319,Z7730,Z3319,Z3319⟩⟩,⟨⟨Z481,Z4950,Z481,Z481⟩,⟨(R u28 Z1413 28),Z5633,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6935 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3644⟩,⟨⟨Z653,(R (R (R Z5250 u36 36) u100 100) u109 109),Z653,Z653⟩,⟨(R Z1788 u36 36),(R Z5716 u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2662,Z7154,Z2662,Z2662⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z982 20),Z5373,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2081 u100 100),Z5844,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7473 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4840 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5485 u109 109),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2269,Z6860,Z2269,Z2269⟩,⟨Z3380,Z7833,Z3380,Z3380⟩⟩,⟨⟨Z517,(R Z5021 u109 109),Z517,Z517⟩,⟨Z1553,(R (R (R Z5655 u36 36) u100 100) u109 109),Z1553,Z1553⟩,⟨(R (R Z2504 u80 80) u128 128),Z6985,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3708⟩,⟨⟨(R u7 Z707 7),(R Z5269 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1898,Z5744,Z1898,Z1898⟩,⟨Z2735,Z7231,Z2735,Z2735⟩,(R (R Z4002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z5393 u109 109) u117 117),Z1077,Z1077⟩,⟨(R Z2161 u46 46),(R Z5872 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3031 57),Z7621,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4874,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1347 28),(R (R Z5589 u36 36) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z6888,Z2310,Z2310⟩,Z3445⟩,⟨⟨Z547,(R Z5056 u127 127),Z547,Z547⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5673 u36 36) u100 100),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u114 Z2599 114),Z7033,(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3762⟩,⟨⟨Z762,Z5293,Z762,Z762⟩,⟨Z1955,(R (R Z5764 u109 109) u117 117),Z1955,Z1955⟩,⟨(R u126 (R u114 Z2815 114) 126),Z7271,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4441,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z5341,Z859,Z859⟩,⟨(R u7 Z1996 7),(R Z5793 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7349,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,Z4784,Z268,Z268⟩,⟨(R u7 Z1141 7),(R Z5442 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2219,Z6731,Z2219,Z2219⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7704,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4925 u36 36) u100 100),Z459,Z459⟩,⟨(R u28 Z1401 28),Z5615,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2413,Z6916,Z2413,Z2413⟩,Z3606⟩,⟨⟨(R Z594 u80 80),Z5236,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1734 u36 36),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2645,Z7111,Z2645,Z2645⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4506 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5359 u36 36) u100 100) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2052 u36 36),(R Z5821 u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z2926 u128 128),(R Z7454 u80 80),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4826 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1224,(R Z5463 u127 127),Z1224,Z1224⟩,⟨Z2241,Z6807,Z2241,Z2241⟩,⟨Z3333,Z7787,Z3333,Z3333⟩⟩,⟨⟨Z485,(R (R Z4991 u36 36) u100 100),Z485,Z485⟩,⟨(R u93 Z1487 93),(R Z5637 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2463,(R Z6942 u80 80),Z2463,Z2463⟩,Z3651⟩,⟨⟨Z663,(R (R Z5255 u36 36) u100 100),Z663,Z663⟩,⟨Z1808,(R Z5725 u109 109),Z1808,Z1808⟩,⟨Z2666,Z7164,Z2666,Z2666⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4635 u109 109) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z986 20),(R Z5378 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u57 Z2089 57),(R Z5848 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z7483 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5491,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2275,Z6869,Z2275,Z2275⟩,⟨Z3386,Z7843,Z3386,Z3386⟩⟩,⟨⟨Z523,(R (R Z5032 u109 109) u117 117),Z523,Z523⟩,⟨(R u93 Z1582 93),(R (R Z5660 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u57 Z2518 57),Z6991,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R u7 Z716 7),Z5274,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2744,Z7241,Z2744,Z2744⟩,Z4023⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4731 u127 127),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1102,(R Z5399 u117 117),Z1102,Z1102⟩,⟨Z2173,Z6057,Z2173,Z2173⟩,⟨(R u121 Z3046 121),Z7630,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4880 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1379,Z1379⟩,⟨(R Z2319 u46 46),Z6893,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3470⟩,⟨⟨Z553,Z5197,Z553,Z553⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5678 u36 36) u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R u114 Z2608 114) u122 122),Z7046,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3789⟩,⟨⟨Z779,(R Z5297 u127 127),Z779,Z779⟩,⟨Z1962,Z5769,Z1962,Z1962⟩,⟨Z2826,Z7275,Z2826,Z2826⟩,(R (R Z4268 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4478 u36 36) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z899 114),Z5345,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u71 Z2012 71),(R Z5798 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2899 u64 64),Z7382,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z289,Z4790,Z289,Z289⟩,⟨(R u7 Z1148 7),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,(R Z6749 u80 80),Z2224,Z2224⟩,⟨(R u126 Z3207 126),Z7714,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z470,(R Z4936 u127 127),Z470,Z470⟩,⟨(R u28 (R u20 Z1405 20) 28),Z5620,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2426,Z6924,Z2426,Z2426⟩,Z3613⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5242,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u114 Z1746 114),(R (R Z5705 u36 36) u100 100),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2652,Z7121,Z2652,Z2652⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),Z5363,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2059,(R (R Z5831 u109 109) u127 127),Z2059,Z2059⟩,⟨(R u57 Z2936 57),(R Z7461 u80 80),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4831,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5469 u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2246,Z6815,Z2246,Z2246⟩,⟨Z3352,Z7812,Z3352,Z3352⟩⟩,⟨⟨Z490,(R (R Z4999 u36 36) u100 100),Z490,Z490⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5647 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6957,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3675⟩,⟨⟨Z687,Z5259,Z687,Z687⟩,⟨(R Z1816 u100 100),(R Z5730 u109 109),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u20 Z2684 20),(R Z7191 u80 80),(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4646 u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5382 u109 109),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u121 Z2117 121),(R Z5852 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7499,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4852,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1313,Z5501,Z1313,Z1313⟩,⟨Z2284,Z6878,Z2284,Z2284⟩,⟨Z3422,Z7849,Z3422,Z3422⟩⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨Z1606,(R (R (R Z5664 u36 36) u100 100) u109 109),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7017,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u7 Z723 7),Z5278,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1931,(R Z5752 u127 127),Z1931,Z1931⟩,⟨(R u62 Z2780 62),Z7260,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4739 u36 36) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨(R Z2185 u122 122),Z6357,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z3059 121),Z7636,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4885 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1387,Z5598,Z1387,Z1387⟩,⟨(R u126 Z2388 126),Z6897,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3503⟩,⟨⟨(R u28 Z558 28),(R Z5204 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z7055,Z2613,Z2613⟩,Z3806⟩,⟨⟨Z811,(R Z5307 u117 117),Z811,Z811⟩,⟨Z1974,(R Z5773 u127 127),Z1974,Z1974⟩,⟨Z2834,Z7283,Z2834,Z2834⟩,(R Z4299 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4486 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),Z5350,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5810 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2910,(R Z7423 u80 80),Z2910,Z2910⟩⟩,⟨⟨Z293,Z4796,Z293,Z293⟩,⟨(R u20 Z1193 20),(R (R Z5451 u36 36) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2233,(R Z6764 u80 80),Z2233,Z2233⟩,⟨(R Z3232 u64 64),Z7726,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z477,(R Z4944 u109 109),Z477,Z477⟩,⟨(R u28 (R u20 Z1409 20) 28),(R Z5627 u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R Z2449 u109 109),Z6929,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3632⟩,⟨⟨(R u93 Z628 93),(R Z5246 u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u114 Z1758 114),Z5710,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2658,Z7145,Z2658,Z2658⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4552 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 (R u20 Z978 20) 28),Z5368,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z2076,(R Z5835 u109 109),Z2076,Z2076⟩,⟨(R u57 Z2946 57),(R Z7467 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4836,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1265 121),(R Z5480 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z6837,Z2254,Z2254⟩,⟨Z3372,Z7826,Z3372,Z3372⟩⟩,⟨⟨Z503,Z5014,Z503,Z503⟩,⟨(R u62 Z1516 62),(R Z5651 u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2485,Z6975,Z2485,Z2485⟩,Z3691⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5264 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1879,Z5735,Z1879,Z1879⟩,⟨(R u114 Z2703 114),(R Z7198 u80 80),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4704,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1047 u29 29),Z5387,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2131 u109 109),(R Z5868 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3021 57),Z7585,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4864 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5507 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2292 u100 100),Z6884,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3428⟩,⟨⟨Z543,(R Z5051 u117 117),Z543,Z543⟩,⟨Z1614,(R (R Z5669 u36 36) u100 100),Z1614,Z1614⟩,⟨(R u114 Z2592 114),Z7025,(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3755⟩,⟨⟨(R u71 Z746 71),(R (R Z5288 u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1950 u46 46),(R Z5757 u117 117),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u62 Z2792 62),Z7265,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4750 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5413 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,(R Z6716 u80 80),Z2189,Z2189⟩,⟨(R Z3092 u64 64),Z7669,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4898 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),(R Z5604 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2394 126),Z6901,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3524⟩,⟨⟨Z564,Z5211,Z564,Z564⟩,⟨(R u65 Z1695 65),(R (R Z5688 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z7073 u80 80),Z2623,Z2623⟩,Z3825⟩,⟨⟨(R u65 Z840 65),(R Z5311 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),(R Z5782 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2840,Z7288,Z2840,Z2840⟩,(R Z4311 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4422 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),Z5320,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5788 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2874 u87 87) u117 117),Z7332,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z247,(R Z4780 u117 117),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5431 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2210,Z6726,Z2210,Z2210⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7698,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z452,(R Z4903 u127 127),Z452,Z452⟩,⟨(R u28 Z1397 28),Z5612,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2407,Z6911,Z2407,Z2407⟩,Z3550⟩,⟨⟨Z581,Z5219,Z581,Z581⟩,⟨(R u65 Z1704 65),(R (R (R Z5698 u36 36) u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2642,(R Z7079 u80 80),Z2642,Z2642⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4501 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5355 u36 36) u100 100) u109 109),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2044,(R Z5818 u109 109),Z2044,Z2044⟩,⟨Z2920,(R Z7440 u80 80),Z2920,Z2920⟩⟩,⟨⟨Z298,(R Z4805 u109 109),Z298,Z298⟩,⟨Z1206,Z5459,Z1206,Z1206⟩,⟨Z2238,Z6803,Z2238,Z2238⟩,⟨Z3321,Z7769,Z3321,Z3321⟩⟩,⟨⟨Z482,(R Z4951 u127 127),Z482,Z482⟩,⟨(R u28 (R u20 Z1414 20) 28),(R Z5634 u117 117),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2454,(R Z6938 u80 80),Z2454,Z2454⟩,Z3645⟩,⟨⟨Z654,(R (R Z5251 u36 36) u100 100),Z654,Z654⟩,⟨(R Z1790 u36 36),(R Z5717 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2663,Z7157,Z2663,Z2663⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4587 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z983 20),(R Z5374 u109 109),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2082 u100 100),Z5845,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7479 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4841 u36 36) u100 100) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R Z5486 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2271,Z6865,Z2271,Z2271⟩,⟨Z3382,Z7834,Z3382,Z3382⟩⟩,⟨⟨Z518,Z5024,Z518,Z518⟩,⟨Z1560,(R (R Z5656 u36 36) u100 100),Z1560,Z1560⟩,⟨(R (R Z2505 u80 80) u128 128),Z6987,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3710⟩,⟨⟨(R u7 Z710 7),Z5270,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1920 u117 117),Z5745,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2740,Z7237,Z2740,Z2740⟩,Z4014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z5394 u109 109),Z1079,Z1079⟩,⟨Z2164,Z5977,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z7624,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4875 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1349 28),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z6889,Z2313,Z2313⟩,Z3449⟩,⟨⟨(R u28 Z549 28),Z5193,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5675 u36 36) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2602 114),Z7035,(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3763⟩,⟨⟨Z773,(R Z5294 u117 117),Z773,Z773⟩,⟨Z1957,(R Z5765 u109 109),Z1957,Z1957⟩,⟨(R u126 (R u114 Z2816 114) 126),Z7272,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4443,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z5342,Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z5794 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,Z7377,Z2878,Z2878⟩⟩,⟨⟨Z269,Z4786,Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R Z5443 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2220,Z6732,Z2220,Z2220⟩,⟨(R u62 Z3183 62),Z7705,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z461,(R Z4929 u109 109),Z461,Z461⟩,⟨(R u28 (R u20 Z1402 20) 28),(R Z5616 u127 127),(R u28 (R u20 Z1402 20) 28),(R u28 (R u20 Z1402 20) 28)⟩,⟨Z2415,(R Z6917 u80 80),Z2415,Z2415⟩,Z3609⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5237,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨Z2646,Z7117,Z2646,Z2646⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4508 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z5360 u36 36) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z2053 u36 36),(R (R Z5822 u109 109) u127 127),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2928 u128 128),(R Z7456 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4828,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1228,(R Z5465 u109 109),Z1228,Z1228⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨Z3335,Z7793,Z3335,Z3335⟩⟩,⟨⟨Z486,(R (R (R Z4994 u36 36) u100 100) u109 109),Z486,Z486⟩,⟨(R u93 Z1490 93),(R Z5643 u117 117),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2472,(R Z6943 u80 80),Z2472,Z2472⟩,Z3663⟩,⟨⟨(R Z677 u46 46),(R (R Z5256 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1813 u100 100),(R Z5727 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2671,Z7166,Z2671,Z2671⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4639 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 (R u20 Z987 20) 28),Z5379,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u57 Z2095 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7485 u80 80),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4846 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1288,Z5492,Z1288,Z1288⟩,⟨Z2278,Z6872,Z2278,Z2278⟩,⟨Z3388,Z7844,Z3388,Z3388⟩⟩,⟨⟨Z525,(R Z5034 u109 109),Z525,Z525⟩,⟨Z1585,(R (R Z5661 u36 36) u100 100),Z1585,Z1585⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7011,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3722⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1924,(R (R Z5749 u117 117) u127 127),Z1924,Z1924⟩,⟨Z2745,Z7243,Z2745,Z2745⟩,Z4030⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4732 u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1103,Z5400,Z1103,Z1103⟩,⟨Z2177,Z6085,Z2177,Z2177⟩,⟨(R u121 Z3047 121),Z7632,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4881 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1381,(R (R Z5595 u36 36) u100 100),Z1381,Z1381⟩,⟨(R Z2320 u46 46),Z6894,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3471⟩,⟨⟨(R u28 Z554 28),Z5198,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1659,(R (R (R Z5679 u36 36) u100 100) u127 127),Z1659,Z1659⟩,⟨(R (R u114 Z2610 114) u122 122),Z7048,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3801⟩,⟨⟨Z780,(R Z5303 u117 117),Z780,Z780⟩,⟨Z1971,(R Z5770 u117 117),Z1971,Z1971⟩,⟨Z2827,Z7277,Z2827,Z2827⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4481 u36 36) u100 100) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u114 Z908 114),Z5347,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u71 Z2013 71),Z5799,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2900 u64 64),Z7388,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z290,(R Z4791 u109 109),Z290,Z290⟩,⟨(R u7 Z1149 7),(R (R Z5447 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,Z6759,Z2226,Z2226⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7717,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨(R u28 Z1406 28),Z5622,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2432,Z6925,Z2432,Z2432⟩,Z3614⟩,⟨⟨Z599,(R Z5243 u117 117),Z599,Z599⟩,⟨(R u114 Z1755 114),(R (R (R Z5706 u36 36) u100 100) u127 127),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2655,Z7123,Z2655,Z2655⟩,Z3858⟩⟩,⟨⟨⟨Z35,Z4541,Z35,Z35⟩,⟨(R u28 (R u20 Z975 20) 28),Z5364,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z2064,(R (R Z5832 u109 109) u117 117),Z2064,Z2064⟩,⟨(R u57 Z2939 57),(R Z7463 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4833,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5472 u127 127),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2248,Z6816,Z2248,Z2248⟩,⟨Z3353,Z7814,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R Z5000 u36 36) u100 100),Z491,Z491⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5648 u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6960,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3677⟩,⟨⟨Z696,(R Z5260 u109 109),Z696,Z696⟩,⟨Z1817,(R (R Z5731 u109 109) u127 127),Z1817,Z1817⟩,⟨(R u114 Z2693 114),(R Z7194 u80 80),(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3882⟩⟩,⟨⟨⟨Z87,(R (R Z4647 u109 109) u127 127),Z87,Z87⟩,⟨Z1023,Z5383,Z1023,Z1023⟩,⟨(R u121 Z2119 121),(R Z5864 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3018,Z7557,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R Z4858 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1322,(R Z5502 u127 127),Z1322,Z1322⟩,⟨Z2287,Z6879,Z2287,Z2287⟩,⟨Z3424,Z7850,Z3424,Z3424⟩⟩,⟨⟨Z538,(R Z5041 u127 127),Z538,Z538⟩,⟨(R u28 Z1607 28),(R (R Z5665 u36 36) u100 100),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u121 Z2548 121),Z7018,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R u7 Z725 7),(R Z5284 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1937,(R Z5753 u109 109),Z1937,Z1937⟩,⟨(R u62 Z2781 62),Z7261,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,Z5410,Z1115,Z1115⟩,⟨(R Z2186 u122 122),Z6525,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z3060 121),Z7638,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4887,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),(R Z5600 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2390 126),Z6898,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3505⟩,⟨⟨(R u28 Z560 28),Z5206,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2614,(R Z7068 u80 80),Z2614,Z2614⟩,Z3808⟩,⟨⟨(R u1 Z814 1),(R Z5308 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,(R Z5779 u117 117),Z1975,Z1975⟩,⟨Z2836,Z7284,Z2836,Z2836⟩,Z4301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4487 u36 36) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5351 u127 127),Z917,Z917⟩,⟨(R u71 Z2021 71),(R Z5811 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2911,(R Z7433 u80 80),Z2911,Z2911⟩⟩,⟨⟨Z294,Z4797,Z294,Z294⟩,⟨(R u20 Z1195 20),(R (R Z5452 u36 36) u100 100),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2234,(R Z6788 u80 80),Z2234,Z2234⟩,⟨(R Z3233 u64 64),Z7727,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z478,Z4945,Z478,Z478⟩,⟨(R u28 Z1410 28),(R (R Z5628 u109 109) u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6931,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3633⟩,⟨⟨(R u93 Z631 93),(R (R Z5247 u36 36) u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1760 u100 100),Z5712,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2659,Z7149,Z2659,Z2659⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4559 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 (R u20 Z979 20) 28),(R Z5369 u117 117),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z2077 u100 100),(R (R Z5836 u109 109) u127 127),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2947 57),(R Z7469 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4837 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5481 u109 109),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,⟨Z3373,Z7828,Z3373,Z3373⟩⟩,⟨⟨Z506,(R Z5017 u117 117),Z506,Z506⟩,⟨(R u62 Z1518 62),(R Z5652 u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2491,Z6981,Z2491,Z2491⟩,Z3692⟩,⟨⟨(R Z703 u94 94),Z5265,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,Z5736,Z1885,Z1885⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7201 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4711 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5389 u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2151,(R Z5869 u117 117),Z2151,Z2151⟩,⟨(R u57 Z3022 57),Z7586,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5508 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2293 u100 100),Z6885,(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3430⟩,⟨⟨Z544,(R Z5052 u117 117),Z544,Z544⟩,⟨(R u28 Z1618 28),(R (R Z5670 u36 36) u100 100),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u114 Z2593 114),Z7027,(R u114 Z2593 114),(R u114 Z2593 114)⟩,Z3756⟩,⟨⟨(R u71 Z748 71),(R Z5289 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1951,Z5759,Z1951,Z1951⟩,⟨(R u126 (R u114 Z2809 114) 126),Z7266,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4768,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5414 u117 117) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2190,Z6718,Z2190,Z2190⟩,⟨(R (R Z3118 u122 122) u128 128),Z7672,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4899 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),Z5606,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2396 u109 109),(R Z6902 u80 80),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3525⟩,⟨⟨(R u28 Z565 28),Z5212,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1698 65),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,(R Z7074 u80 80),Z2625,Z2625⟩,Z3826⟩,⟨⟨(R u65 Z843 65),(R Z5312 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5783 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2848,Z7289,Z2848,Z2848⟩,(R (R Z4322 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4424 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),Z5324,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),(R Z5791 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7336,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z263,Z4781,Z263,Z263⟩,⟨(R u7 Z1137 7),Z5440,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2212,Z6727,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7700,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z453,Z4921,Z453,Z453⟩,⟨(R u28 Z1398 28),(R Z5613 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2409,Z6912,Z2409,Z2409⟩,Z3566⟩,⟨⟨Z587,(R Z5221 u127 127),Z587,Z587⟩,⟨Z1706,(R (R Z5699 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2643,(R Z7081 u80 80),Z2643,Z2643⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4502 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5356 u36 36) u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2046,(R (R Z5819 u109 109) u117 117),Z2046,Z2046⟩,⟨Z2923,(R Z7443 u80 80),Z2923,Z2923⟩⟩,⟨⟨(R u7 Z302 7),Z4811,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,(R Z5460 u117 117),Z1222,Z1222⟩,⟨Z2239,Z6804,Z2239,Z2239⟩,⟨Z3326,Z7777,Z3326,Z3326⟩⟩,⟨⟨Z483,(R (R Z4954 u36 36) u100 100),Z483,Z483⟩,⟨(R u93 Z1484 93),Z5635,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2459,(R Z6939 u80 80),Z2459,Z2459⟩,Z3647⟩,⟨⟨Z657,(R (R Z5253 u36 36) u100 100),Z657,Z657⟩,⟨Z1791,Z5718,Z1791,Z1791⟩,⟨Z2664,Z7158,Z2664,Z2664⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4590 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 (R u20 Z984 20) 28),Z5375,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z2083,(R Z5846 u127 127),Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R Z7480 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4842 u36 36) u100 100),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1277 121),(R (R Z5487 u109 109) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2272,Z6866,Z2272,Z2272⟩,⟨Z3384,Z7837,Z3384,Z3384⟩⟩,⟨⟨Z519,(R Z5029 u109 109),Z519,Z519⟩,⟨(R Z1574 u29 29),(R (R Z5658 u36 36) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6988,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3713⟩,⟨⟨(R u7 Z713 7),Z5272,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5746 u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2741,Z7239,Z2741,Z2741⟩,Z4021⟩⟩,⟨⟨⟨Z141,Z4723,Z141,Z141⟩,⟨Z1098,(R Z5395 u109 109),Z1098,Z1098⟩,⟨Z2166,Z6021,Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z7627,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R Z4876 u109 109),Z387,Z387⟩,⟨Z1358,(R (R Z5591 u36 36) u100 100),Z1358,Z1358⟩,⟨(R Z2316 u46 46),Z6890,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3458⟩,⟨⟨Z551,Z5195,Z551,Z551⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z5676 u36 36) u100 100) u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u114 Z2605 114),(R Z7038 u80 80),(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z3786⟩,⟨⟨Z774,Z5295,Z774,Z774⟩,⟨Z1959,(R Z5766 u109 109),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z7273,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4469 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z875 20),Z5343,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u71 Z2007 71),(R (R Z5795 u109 109) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2884,Z7378,Z2884,Z2884⟩⟩,⟨⟨Z270,(R (R Z4787 u36 36) u100 100),Z270,Z270⟩,⟨(R u7 Z1145 7),(R (R Z5444 u36 36) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2221,(R Z6733 u80 80),Z2221,Z2221⟩,⟨(R u62 Z3192 62),Z7708,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z467,(R Z4933 u117 117),Z467,Z467⟩,⟨(R u28 (R u20 Z1403 20) 28),(R Z5617 u109 109),(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2417,Z6918,Z2417,Z2417⟩,Z3610⟩,⟨⟨(R Z596 u92 92),(R Z5239 u109 109),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1743,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1743,Z1743⟩,⟨Z2647,Z7119,Z2647,Z2647⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z5361 u36 36) u100 100),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R Z2055 u36 36),(R (R Z5828 u109 109) u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2930 u128 128),(R Z7457 u80 80),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4829,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5466,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2243,Z6812,Z2243,Z2243⟩,⟨Z3341,Z7802,Z3341,Z3341⟩⟩,⟨⟨Z488,(R (R Z4995 u36 36) u100 100),Z488,Z488⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5645,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6945 u80 80),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3665⟩,⟨⟨Z683,(R (R (R Z5257 u36 36) u100 100) u127 127),Z683,Z683⟩,⟨(R Z1814 u100 100),(R (R Z5728 u109 109) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2673 20),Z7167,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4642 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u20 Z988 20) 28),Z5380,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u57 Z2102 57),Z5850,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7496,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4847 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1291 28),(R Z5493 u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2280,Z6874,Z2280,Z2280⟩,⟨Z3390,Z7845,Z3390,Z3390⟩⟩,⟨⟨Z526,Z5037,Z526,Z526⟩,⟨(R u93 Z1591 93),(R (R (R Z5662 u36 36) u100 100) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7012,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3733⟩,⟨⟨(R u7 Z720 7),(R Z5276 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨Z2772,Z7244,Z2772,Z2772⟩,(R Z4033 u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4735,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1106,Z5401,Z1106,Z1106⟩,⟨Z2180,Z6087,Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7634,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4882 u109 109) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,(R (R Z5596 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2321,Z6895,Z2321,Z2321⟩,Z3472⟩,⟨⟨Z555,(R Z5200 u109 109),Z555,Z555⟩,⟨(R u1 Z1663 1),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7052,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3803⟩,⟨⟨Z783,Z5304,Z783,Z783⟩,⟨Z1972,Z5771,Z1972,Z1972⟩,⟨Z2829,Z7278,Z2829,Z2829⟩,(R Z4283 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4482 u36 36) u100 100) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z909 114),(R Z5348 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2016 71),(R Z5807 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2902 u64 64),Z7392,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z291,Z4792,Z291,Z291⟩,⟨Z1182,(R (R Z5449 u36 36) u100 100),Z1182,Z1182⟩,⟨Z2230,Z6760,Z2230,Z2230⟩,⟨Z3228,Z7719,Z3228,Z3228⟩⟩,⟨⟨Z473,(R (R Z4940 u36 36) u100 100),Z473,Z473⟩,⟨(R u28 Z1407 28),(R Z5624 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2434,Z6927,Z2434,Z2434⟩,Z3615⟩,⟨⟨(R Z620 u29 29),Z5244,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1756,(R (R (R Z5707 u36 36) u100 100) u127 127),Z1756,Z1756⟩,⟨Z2656,Z7124,Z2656,Z2656⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R Z5365 u109 109),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2070,(R (R Z5833 u109 109) u117 117),Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R Z7464 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4834 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R Z5473 u109 109),Z1235,Z1235⟩,⟨Z2249,Z6817,Z2249,Z2249⟩,⟨Z3355,Z7823,Z3355,Z3355⟩⟩,⟨⟨Z492,(R (R (R Z5001 u36 36) u100 100) u127 127),Z492,Z492⟩,⟨(R u62 Z1513 62),(R (R Z5649 u117 117) u127 127),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2481,Z6969,Z2481,Z2481⟩,Z3689⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5261,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u114 Z2694 114),(R Z7195 u80 80),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4659 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1044 u29 29),Z5385,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u121 Z2123 121),(R (R Z5865 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3019 57),Z7564,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4859,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5503 u117 117),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2289 u100 100),Z6881,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3425,Z7851,Z3425,Z3425⟩⟩,⟨⟨Z540,Z5049,Z540,Z540⟩,⟨(R u28 Z1611 28),(R (R Z5667 u36 36) u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u114 Z2589 114),Z7021,(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R Z5285 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1945 u46 46),Z5754,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2786 62),Z7262,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4091 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4744,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5411 u127 127),Z1118,Z1118⟩,⟨(R Z2187 u122 122),Z6713,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3069 u127 127),Z7639,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4888 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z5601,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2391 126),Z6899,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R u28 Z562 28),(R Z5207 u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1692 65),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,(R Z7069 u80 80),Z2619,Z2619⟩,Z3823⟩,⟨⟨(R u1 Z823 1),(R (R Z5309 u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1976,Z5780,Z1976,Z1976⟩,⟨Z2838,Z7286,Z2838,Z2838⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4494 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R (R Z5352 u36 36) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2022 71),(R (R Z5813 u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,(R Z7435 u80 80),Z2914,Z2914⟩⟩,⟨⟨Z295,(R Z4798 u127 127),Z295,Z295⟩,⟨Z1197,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1197,Z1197⟩,⟨Z2235,(R Z6789 u80 80),Z2235,Z2235⟩,⟨(R Z3234 u64 64),Z7728,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z479,(R Z4948 u117 117),Z479,Z479⟩,⟨(R u28 (R u20 Z1411 20) 28),(R Z5630 u109 109),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6932 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3635⟩,⟨⟨(R Z647 u109 109),(R (R Z5248 u36 36) u100 100),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1779,(R Z5713 u117 117),Z1779,Z1779⟩,⟨Z2660,Z7151,Z2660,Z2660⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4563,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z980 20),Z5371,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2078 u100 100),(R (R Z5837 u109 109) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2948 57),(R Z7470 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4838 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1270 121),(R Z5483 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,⟨Z3375,Z7829,Z3375,Z3375⟩⟩,⟨⟨Z514,Z5018,Z514,Z514⟩,⟨(R u62 Z1519 62),(R (R Z5653 u36 36) u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2501 u128 128),Z6983,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3696⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5266,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1893,(R Z5737 u127 127),Z1893,Z1893⟩,⟨Z2720,Z7224,Z2720,Z2720⟩,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4713 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5390 u109 109),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2157 u46 46),(R (R Z5870 u117 117) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3029 57),Z7602,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4868 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,(R (R Z5587 u36 36) u100 100),Z1341,Z1341⟩,⟨(R Z2294 u100 100),(R Z6886 u80 80),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3441⟩,⟨⟨Z545,(R (R Z5053 u117 117) u127 127),Z545,Z545⟩,⟨(R u28 Z1623 28),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u114 Z2596 114),Z7028,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3758⟩,⟨⟨(R u71 Z749 71),(R Z5290 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1952,(R Z5761 u109 109),Z1952,Z1952⟩,⟨(R u126 Z2812 126),Z7267,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4771,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),Z5415,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2194,Z6720,Z2194,Z2194⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7679,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4900 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5607 u127 127),Z1393,Z1393⟩,⟨Z2401,Z6906,Z2401,Z2401⟩,Z3527⟩,⟨⟨(R u28 Z566 28),(R Z5214 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1700 65),(R (R Z5690 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7075 u80 80),Z2632,Z2632⟩,Z3827⟩,⟨⟨(R u65 Z845 65),(R (R Z5315 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),(R Z5784 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2850,(R Z7293 u80 80),Z2850,Z2850⟩,Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26726 ok26726)
