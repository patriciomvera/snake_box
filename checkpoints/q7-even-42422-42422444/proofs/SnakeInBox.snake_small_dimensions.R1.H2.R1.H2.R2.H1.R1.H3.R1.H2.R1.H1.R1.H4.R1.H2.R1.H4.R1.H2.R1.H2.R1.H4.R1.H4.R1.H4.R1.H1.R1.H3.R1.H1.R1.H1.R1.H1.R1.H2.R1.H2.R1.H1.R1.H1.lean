import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s32338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 999880487445233684) (lf 90117)) (node (lf 89464347826474012186542088) (lf 131952938975276) (lf 936859780147445834) (lf 89464347826474012186542088)) (node (lf 121510062301325) (lf 9372026965513663807564) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584211025) (lf 134702523007032) (lf 7584211025) (lf 7584211025))) (node (node (lf 112711552966797) (lf 136347495776267) (lf 7010483408616565243930) (lf 112711552966797)) (node (lf 12282388643) (lf 9371927873127721943092) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406084) (lf 1144050653250650218) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523735135) (lf 6272559592575707807752) (lf 8523735135) (lf 8523735135))) (node (node (lf 5972877333) (lf 981870487116922908) (lf 999890383049900068) (lf 5972877333)) (node (lf 1126004372998078634) (lf 9150539925943575281722) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 1130494775867523092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 828737102924939272) (lf 3277089) (lf 3277089))) (node (node (lf 1564833) (lf 1080973869248479272) (lf 936842186350706730) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 139652607492186) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 1103503965234642976) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440973) (lf 720652910891106316) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 94564442800139) (lf 7674755343157132083220) (lf 1597587)) (node (lf 12483649698) (lf 9150611975841031946284) (lf 12483649698) (lf 12483649698)) (node (lf 6375989319) (lf 1026938369496318038) (lf 6375989319) (lf 6375989319)) (node (lf 974947) (lf 1103503967247908926) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 7379472334386467536924) (lf 882790196339834906) (lf 2214731785)) (node (lf 134152768102548) (lf 837769593363054646) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311441748119) (lf 1103483072902791176) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 7969669054559328321544) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832359645192) (lf 837764092583575592) (lf 1071961172301299748) (lf 10330573028832359645192)) (node (lf 17114325179) (lf 9150620990736868098106) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 1130491477466808342) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326251) (lf 999873890375745544) (lf 3326251) (lf 3326251))) (node (node (lf 2886000675) (lf 117654858416168) (lf 8781505964177399201848) (lf 2886000675)) (node (lf 48933166948361) (lf 16107044970) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 134704133701668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424599) (lf 7453277316283856453644) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 1080966172666970123) (lf 792716001010810902) (lf 10000375941)) (node (lf 129754184654988) (lf 119858847760436) (lf 129754184654988) (lf 129754184654988)) (node (lf 16107839688) (lf 9150612001129799385178) (lf 16107839688) (lf 16107839688)) (node (lf 1728691) (lf 134704133701702) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 100066027552796) (lf 7453250305681208459296) (lf 14161207443)) (node (lf 105015642841239) (lf 9150503894947532996662) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973401673) (lf 1130534357481406472) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 7969714090555602108424) (lf 3326217) (lf 3326217))) (node (node (lf 120409073885339) (lf 98963160465448) (lf 7674638259462424887334) (lf 120409073885339)) (node (lf 55530505183301) (lf 117661435084876) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690018337) (lf 1130491477735243802) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 6272559594774731063308) (lf 3506485) (lf 3506485))) (node (node (lf 56628540153895) (lf 126450951569448) (lf 1071957873766760504) (lf 56628540153895)) (node (lf 972891882211803272) (lf 9150566955237920948296) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 61030076604459) (lf 1130514568285077542) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408231) (lf 8781559983183671934988) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13422895236) (lf 112157300195339) (lf 8191183113528157863958) (lf 13422895236)) (node (lf 11216124826914795094032) (lf 8855355988668131672116) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8043744303020015894674) (lf 1144046255204073568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032793) (lf 1103503968992739416) (lf 8121032793) (lf 8121032793))) (node (node (lf 810733704834072708) (lf 10469851164) (lf 882793494874718240) (lf 810733704834072708)) (node (lf 8120639541) (lf 109963645616186) (lf 8120639541) (lf 8120639541)) (node (lf 1117012018962530504) (lf 134699570216972) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326231) (lf 6789149491433807593480) (lf 3326231) (lf 3326231))) (node (node (lf 88521223397517) (lf 14227767336) (lf 882796793409601574) (lf 88521223397517)) (node (lf 125907571875973) (lf 136353669906516) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 137999446999072) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567))) (node (node (lf 31339370061863) (lf 9150395803058917769260) (lf 972885278631592004) (lf 31339370061863)) (node (lf 44535388921925) (lf 9372026963314640552008) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856929839) (lf 1130534359763107882) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359091) (lf 7674539170375017906196) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548871) (lf 94560953106443) (lf 6494019607249497178132) (lf 548871)) (node (lf 58827831877675) (lf 918828888426643500) (lf 1071978764487688286) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 9150566961834990714964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161841) (lf 1130525564609478712) (lf 7584161841) (lf 7584161841))) (node (node (lf 112161730035853) (lf 810733698323644444) (lf 720660609754202138) (lf 112161730035853)) (node (lf 6863008549520194945170) (lf 1144013269855109172) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002018649834291348) (lf 1103463281693196296) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 14093884494345342271550) (lf 7674512142180183867400) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3825393673) (lf 1026906483659112476) (lf 93463186325540) (lf 3825393673)) (node (lf 9224227823600260169882) (lf 9371909862027747311674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1130504671472320532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162407) (lf 7231979435594699227144) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 112156629106728) (lf 7969822198936891752496) (lf 1826971)) (node (lf 57729259987013) (lf 16107044960) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973802210) (lf 137999849668644) (lf 15973802210) (lf 15973802210)) (node (lf 3178833) (lf 765688905285795852) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 12080021515) (lf 1071938082557460500) (lf 872488965)) (node (lf 24741897609229) (lf 9371981911925203976236) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1144031961552781398) (lf 53331750395977) (lf 53331750395977)) (node (lf 811059) (lf 1130534361105285182) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 8043555121041219354652) (lf 747685501624156192) (lf 5436088337)) (node (lf 31339772698647) (lf 112162400469046) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761685926038) (lf 1103489669972656136) (lf 118761685926038) (lf 118761685926038)) (node (lf 3285391) (lf 693629114103578632) (lf 3285391) (lf 3285391))) (node (node (lf 32437539397651) (lf 981879282806915112) (lf 114354578571300) (lf 32437539397651)) (node (lf 4765294659) (lf 112163608428616) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1130500273559961622) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506477) (lf 909801898499457032) (lf 3506477) (lf 3506477))) (node (node (lf 12013887651) (lf 119853881704488) (lf 936849882932101176) (lf 12013887651)) (node (lf 57729796874249) (lf 139654083887216) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 16442523684) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473755) (lf 7231952416195958210572) (lf 3473755) (lf 3473755)))) (node (node (node (lf 73735) (lf 14362001419) (lf 7674593214670058078230) (lf 73735)) (node (lf 7449485359) (lf 12080463924) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 9371981937213971415130) (lf 6107619411) (lf 6107619411)) (node (lf 2007253) (lf 16442523718) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 7379535384781250838556) (lf 792721500045443104) (lf 1220629)) (node (lf 855785096552530070) (lf 8486466144289054965814) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6510288981) (lf 1130488178260787212) (lf 6510288981) (lf 6510288981)) (node (lf 3293453) (lf 765686706262540296) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 837769590141796392) (lf 7231952430489609371686) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 126457528238156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 1130496975293464602) (lf 6510288977) (lf 6510288977)) (node (lf 3473719) (lf 7231790286609372577804) (lf 3473719) (lf 3473719))) (node (node (lf 88859811120685952419553286) (lf 131948912394280) (lf 1071961172301365310) (lf 88859811120685952419553286)) (node (lf 58829979639883) (lf 1144024264971386952) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630361895557480490) (lf 1103478677137915946) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342697) (lf 5682272796012252938260) (lf 3342697) (lf 3342697)))) (node (node (node (lf 352267) (lf 117654187327499) (lf 936831191234428950) (lf 352267)) (node (lf 16107577516) (lf 8412670159695316156468) (lf 16107577516) (lf 16107577516)) (node (lf 12544182333624451366932) (lf 9150621013826612281444) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712106168) (lf 1130534363252768862) (lf 16712106168) (lf 16712106168))) (node (node (lf 7822230220957683957892) (lf 9150485866255372320796) (lf 87967910117408) (lf 7822230220957683957892)) (node (lf 136351858475188) (lf 119859250413626) (lf 136351858475188) (lf 136351858475188)) (node (lf 136354006204616) (lf 1130517865075179532) (lf 136354006204616) (lf 136354006204616)) (node (lf 3490073) (lf 7453232278088559411208) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230797) (lf 15301640232) (lf 1071947978161831974) (lf 121506572230797)) (node (lf 125908377182341) (lf 125358687682646) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 1103478676466827296) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162439) (lf 6125012663782550487052) (lf 3162439) (lf 3162439))) (node (node (lf 57728185999399) (lf 102266124582956) (lf 999910174259494982) (lf 57728185999399)) (node (lf 1495239061920104516) (lf 963882476886474828) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438324303) (lf 1130507971886301232) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506547) (lf 6493974571253223391252) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286739) (lf 6442778635) (lf 7674674278363839266836) (lf 286739)) (node (lf 90068884478223274941366282) (lf 8043744281021662281772) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707854107422429315212) (lf 1026937270387376212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192107185) (lf 1130511271360757822) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 963856087935942684) (lf 6494019610548032061466) (lf 385041)) (node (lf 1387139475112869908) (lf 9371972909123995729972) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775720983) (lf 1103469878763061256) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555359906676926) (lf 675614713312362504) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5972959253) (lf 9150611967044938924060) (lf 96761721258020) (lf 5972959253)) (node (lf 69823216705583) (lf 9150566947541339553850) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832853197) (lf 1103496267847827476) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 882780298453483528) (lf 3309863) (lf 3309863))) (node (node (lf 999903581619568790) (lf 963886874261880872) (lf 972874282441424944) (lf 999903581619568790)) (node (lf 44535120453641) (lf 15301689444) (lf 44535120453641) (lf 44535120453641)) (node (lf 130857387704486) (lf 138000520839204) (lf 130857387704486) (lf 130857387704486)) (node (lf 3375445) (lf 6789149493632830849036) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 98963160465419) (lf 6789122477532624715798) (lf 1409392645)) (node (lf 1351104630041640972) (lf 100067638165556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 9150621006130030886998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 1103496271069052996) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 6862999529118679597084) (lf 87967909838880) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 12214599734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 1130514566271811592) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 6125039683181291503624) (lf 3449251) (lf 3449251))) (node (node (lf 10404368996933625331722) (lf 1080958476085461032) (lf 936859778536783908) (lf 10404368996933625331722)) (node (lf 14161584323) (lf 13422559304) (lf 14161584323) (lf 14161584323)) (node (lf 12913288357382577635406) (lf 1130511268676403222) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3244337) (lf 972852293282758664) (lf 3244337) (lf 3244337))) (node (node (lf 29140078370853) (lf 131948912312360) (lf 1071957873766481976) (lf 29140078370853)) (node (lf 119311039013061) (lf 9150503904843137646664) (lf 119311039013061) (lf 119311039013061)) (node (lf 57731139051561) (lf 1103478676869480486) (lf 57731139051561) (lf 57731139051561)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 15435874315) (lf 6494019608349008805910) (lf 1122313)) (node (lf 4228243495) (lf 7527172400960118521908) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 125351439925344) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 1130522267282505802) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 837755299711893532) (lf 792721502327144480) (lf 46732801187861)) (node (lf 31339772813353) (lf 9150566945342316298294) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769417) (lf 137998104821772) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 882780298319003656) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 1144014369366392872) (lf 7969822193439333613606) (lf 18143888236557)) (node (lf 125907571876035) (lf 139651667968076) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 7969660049559096819724) (lf 3473723) (lf 3473723))) (node (node (lf 15436406946) (lf 1144046255204073512) (lf 936856480001867844) (lf 15436406946)) (node (lf 99740291233317385788735498) (lf 1035937872572366920) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 1130511270018580522) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 7453160227091591118868) (lf 3457387) (lf 3457387)))) (node (node (node (lf 42333143932933) (lf 1080983764853276683) (lf 8191264178321450680342) (lf 42333143932933)) (node (lf 3959857203) (lf 8043744285419708792884) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 1144039658134257764) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 5903588682303826657288) (lf 2056379) (lf 2056379))) (node (node (lf 10256777044238822162438) (lf 9371864809538799108124) (lf 972865487422292000) (lf 10256777044238822162438)) (node (lf 1531963) (lf 12483117114) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 1103464382010146836) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 747672311913824264) (lf 3244315) (lf 3244315))) (node (node (lf 121506572181645) (lf 16643981352) (lf 1071947978162110502) (lf 121506572181645)) (node (lf 8412670170696942895236) (lf 136353804124246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134156258156770) (lf 1103486373048336416) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293511) (lf 7231817308207136849932) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128485) (lf 112161729380396) (lf 999913472794427462) (lf 57727649128485)) (node (lf 121510062301387) (lf 1035940071327137868) (lf 121510062301387) (lf 121510062301387)) (node (lf 139654084813030) (lf 1130514568956166192) (lf 139654084813030) (lf 139654084813030)) (node (lf 3449251) (lf 720657308937617428) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 810742494416699403) (lf 882786897804951572) (lf 1204357)) (node (lf 102266125508770) (lf 1026915279752134700) (lf 102266125508770) (lf 102266125508770)) (node (lf 6376005711) (lf 8412697199984778100822) (lf 6376005711) (lf 6376005711)) (node (lf 132507124990128) (lf 1103496270666399806) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1140957193) (lf 1116978477548240924) (lf 7453277323980437848090) (lf 1140957193)) (node (lf 101716973740181) (lf 102266795671606) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 1130494775062216712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991345) (lf 7010438362724686807048) (lf 991345) (lf 991345))) (node (node (lf 5972959241) (lf 1116978477548781596) (lf 101159767834660) (lf 5972959241)) (node (lf 1432213954964668462) (lf 8486529196882861523002) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 14832738461) (lf 1130525562193559572) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 882780300735184904) (lf 3162411) (lf 3162411))) (node (node (lf 1319068) (lf 981902372551442472) (lf 1071953475720249392) (lf 1319068)) (node (lf 48933703852101) (lf 15435907174) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273498665) (lf 134703328296996) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 7453250294686092181516) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 12482723851) (lf 7674566193072293806102) (lf 4630814725)) (node (lf 96768634470540) (lf 109963242962996) (lf 96768634470540) (lf 96768634470540)) (node (lf 131955422757064) (lf 1035947767908532314) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056403) (lf 134703328591940) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 810733701947621404) (lf 7674593220167616217120) (lf 12013707411)) (node (lf 101717107957911) (lf 131953610063926) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 1103503963624030216) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 7231844327605877866504) (lf 3178761) (lf 3178761))) (node (node (lf 12550643867) (lf 954862082686615592) (lf 130849266532388) (lf 12550643867)) (node (lf 1017928978064244931) (lf 131954818023496) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 17114587351) (lf 1103500666028621846) (lf 17114587351) (lf 17114587351)) (node (lf 3375413) (lf 5682263784414951669772) (lf 3375413) (lf 3375413))) (node (node (lf 55528894341157) (lf 125351439925288) (lf 7969930289725995352120) (lf 55528894341157)) (node (lf 118761216090308) (lf 963880277863219272) (lf 118761216090308) (lf 118761216090308)) (node (lf 66527500509225) (lf 1103486373450989606) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424613) (lf 1071933684510670860) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605864921497911300) (lf 17046683659) (lf 7674638250666331865110) (lf 79791760605864921497911300)) (node (lf 62125695672361) (lf 9150485879449511854132) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1080990361923141728) (lf 14430134467) (lf 14430134467)) (node (lf 7986798679) (lf 1130525566220091472) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 119857237147676) (lf 7674674284960909033504) (lf 99516339626117)) (node (lf 66524279136297) (lf 1144014369366736950) (lf 66524279136297) (lf 66524279136297)) (node (lf 119311441764553) (lf 1103483073171226636) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211543) (lf 999873890375467016) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635340) (lf 1116994970222805032) (lf 7674701309857208188966) (lf 1279039888305635340)) (node (lf 117111747322053) (lf 125358553464916) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369789603) (lf 1130522264061280282) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 5903633720499123699724) (lf 3211583) (lf 3211583))) (node (node (lf 26940786663461) (lf 8043591158634331406380) (lf 909834883848290372) (lf 26940786663461)) (node (lf 14631403723) (lf 1080973869248757832) (lf 14631403723) (lf 14631403723)) (node (lf 1957999) (lf 1130517867088445482) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 6789095454835348815892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 81000834017446539126980612) (lf 139646433230859) (lf 720660605190799386) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 9371909858729212428340) (lf 12550840499) (lf 12550840499)) (node (lf 121510599237829) (lf 1117019159479009382) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007261) (lf 5682263782215928414216) (lf 2007261) (lf 2007261))) (node (node (lf 117659959222418) (lf 9150539909450900865052) (lf 91264163037220) (lf 117659959222418)) (node (lf 1414162721943142426) (lf 7896107285733515526202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350171) (lf 1130491477332590612) (lf 122610379350171) (lf 122610379350171)) (node (lf 3473693) (lf 6789194527430081380360) (lf 3473693) (lf 3473693))) (node (node (lf 990878240020267148) (lf 109957605818408) (lf 7453313361573549899818) (lf 990878240020267148)) (node (lf 98530627489893313900199942) (lf 126458467762266) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 1130514567882424352) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 6125039685380314759180) (lf 3162443) (lf 3162443))) (node (node (lf 31339370061833) (lf 11543511084) (lf 122052770775110) (lf 31339370061833)) (node (lf 121509793849485) (lf 9371972922318135263308) (lf 121509793849485) (lf 121509793849485)) (node (lf 17047609574) (lf 138000521297968) (lf 17047609574) (lf 17047609574)) (node (lf 3219847) (lf 720657311219318804) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 81370840072212) (lf 155653)) (node (lf 89464347826477860678582280) (lf 136350985551916) (lf 972891875701358672) (lf 89464347826477860678582280)) (node (lf 130306155323533) (lf 963886874932985940) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210993) (lf 1103496270263746616) (lf 7584210993) (lf 7584210993))) (node (node (lf 94568470126724) (lf 1117024657037197323) (lf 7231844337501482516506) (lf 94568470126724)) (node (lf 12282388627) (lf 1026919677798645812) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 9372063014101892137072) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523735103) (lf 7010429355525432049672) (lf 8523735103) (lf 8523735103))) (node (node (lf 2214780937) (lf 8486484144393913319452) (lf 91266444738596) (lf 2214780937)) (node (lf 1126004372998078618) (lf 8043744288718243676218) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1130496974890811412) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178789) (lf 7674674271766769500168) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 1117002666804314152) (lf 1071950177185087530) (lf 1826977)) (node (lf 1646665) (lf 15301640288) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 1130525562998865952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 7453205258689818394636) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 7969930269934786052116) (lf 1597603)) (node (lf 1417261) (lf 9371972904725949218860) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 117654858498134) (lf 7449731143) (lf 7449731143)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 7527046286976412385308) (lf 909811792090808346) (lf 3288473609)) (node (lf 1499191) (lf 9150422830154240180278) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1130504670667014152) (lf 122610110881943) (lf 122610110881943)) (node (lf 3219847) (lf 675614717875765256) (lf 3219847) (lf 3219847))) (node (node (lf 10330573028833030750216) (lf 11543085096) (lf 909834881834975268) (lf 10330573028833030750216)) (node (lf 17114325175) (lf 9371981919621785370682) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 137998775910422) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 74773770584072) (lf 3375405) (lf 3375405))) (node (node (lf 11476983971) (lf 1117010363385823272) (lf 7453367412465659838520) (lf 11476983971)) (node (lf 57729259970569) (lf 16643981418) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 138002668584996) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490135) (lf 7674638245168773726220) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 13422362635) (lf 82468069998614) (lf 13221601413)) (node (lf 3288719403) (lf 12080382004) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 9371972930014716657754) (lf 1728595) (lf 1728595)) (node (lf 1126034062429536434) (lf 138002668585030) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 12013756563) (lf 8486322014807327686684) (lf 7969759139746015428640) (lf 12013756563)) (node (lf 100617327796375) (lf 9371864823832450269238) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 1103463281961631756) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 8191075019440519381000) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 1080962874132037672) (lf 7969786164642314584102) (lf 12550627475)) (node (lf 55531042054213) (lf 119860458373196) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 134700509462554) (lf 6510338129) (lf 6510338129)) (node (lf 3522869) (lf 6493920523659648335884) (lf 3522869) (lf 3522869))) (node (node (lf 88858040197222780681601030) (lf 1080990361923141672) (lf 882809987549134910) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 9371927884122838220872) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 1130525563401519142) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457383) (lf 936825695286984716) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1638537) (lf 1080976068271767563) (lf 8191210135125922136086) (lf 1638537)) (node (lf 1450156) (lf 9150503893848021368884) (lf 1450156) (lf 1450156)) (node (lf 1744981) (lf 1144050653250650208) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 134704670769240) (lf 8120901689) (lf 8120901689))) (node (node (lf 954848892909928580) (lf 131951865233436) (lf 909815090625691680) (lf 954848892909928580)) (node (lf 8120639529) (lf 112162668904506) (lf 8120639529) (lf 8120639529)) (node (lf 119311374647496) (lf 137998105100300) (lf 119311374647496) (lf 119311374647496)) (node (lf 3375385) (lf 7010510420318724866056) (lf 3375385) (lf 3375385))) (node (node (lf 121506840682651) (lf 14362001448) (lf 909818389160575014) (lf 121506840682651)) (node (lf 125908377247941) (lf 139652204838996) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731139018789) (lf 1103473178908606496) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178821) (lf 675616914617319436) (lf 3178821) (lf 3178821))) (node (node (lf 26940786663433) (lf 9371756731943835041836) (lf 999906876395864132) (lf 26940786663433)) (node (lf 44535388921869) (lf 9372062992111659581512) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574823) (lf 1103483075587145776) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391859) (lf 720657306655916052) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 155659) (lf 98959536488459) (lf 7453250299084138692628) (lf 155659)) (node (lf 58827831894059) (lf 9371864818334892130348) (lf 58827831894059) (lf 58827831894059)) (node (lf 8117504253868195217548) (lf 1026937269984690260) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454063665) (lf 134702523285560) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828892453707908) (lf 10469310492) (lf 909811792090529818) (lf 918828892453707908)) (node (lf 1482805) (lf 1026919678201331764) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130484879457419272) (lf 1761367) (lf 1761367)) (node (lf 140204511707358) (lf 666607518621007880) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 5972877321) (lf 85769021292572) (lf 909820588183601188) (lf 5972877321)) (node (lf 1564735) (lf 981886979791339578) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1103486372243030036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211559) (lf 7674701293364533772296) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 1026932871938015272) (lf 7674701315354766327856) (lf 1564823)) (node (lf 40136939708425) (lf 16643981408) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857387704486) (lf 134701583253540) (lf 130857387704486) (lf 130857387704486)) (node (lf 3211601) (lf 76970511859724) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 918833285130780683) (lf 720658406167543830) (lf 1409359877)) (node (lf 26941055082509) (lf 1080958476085968940) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 8486529212276024311894) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 134703328313412) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 774704904257503260) (lf 792721498568949792) (lf 5436219409)) (node (lf 34638307581975) (lf 116560447045686) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060287959190) (lf 1130511267736879112) (lf 122060287959190) (lf 122060287959190)) (node (lf 3293443) (lf 7674539163777948139528) (lf 3293443) (lf 3293443))) (node (node (lf 50029725442067) (lf 94564442800168) (lf 118753161953316) (lf 50029725442067)) (node (lf 5033730115) (lf 116561655005256) (lf 5033730115) (lf 5033730115)) (node (lf 69825364418639) (lf 1103483073842315286) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522861) (lf 7969930263337716285448) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 1117012562409111592) (lf 972878680487936056) (lf 15235113123)) (node (lf 57730333745161) (lf 139654620758136) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454227497) (lf 16845176868) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490139) (lf 828739301948194828) (lf 3490139) (lf 3490139)))) (node (node (node (lf 188423) (lf 14630469643) (lf 7969741119849947774998) (lf 188423)) (node (lf 3154468903) (lf 131953475846196) (lf 3154468903) (lf 3154468903)) (node (lf 6107586627) (lf 1144034160576118874) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 16845176902) (lf 2007221) (lf 2007221))) (node (node (lf 3557007381) (lf 7527109337371195686940) (lf 7674638256163890004000) (lf 3557007381)) (node (lf 828762948696850582) (lf 9150548930943806783542) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526426865737) (lf 1103469879031496716) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 792708304429416456) (lf 3326221) (lf 3326221))) (node (node (lf 981886983818403986) (lf 12214255656) (lf 828753595599355942) (lf 981886983818403986)) (node (lf 97926681115941660810297348) (lf 13691076684) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 1130500273828397082) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522871) (lf 666609715362562060) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120685952352403462) (lf 136347495776296) (lf 936853183077679166) (lf 88859811120685952352403462)) (node (lf 58829979607107) (lf 8486529204579442917448) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177957) (lf 1130500274902138922) (lf 16175177957) (lf 16175177957)) (node (lf 3359083) (lf 5903633724897170210836) (lf 3359083) (lf 3359083)))) (node (node (node (lf 614411) (lf 117654858416139) (lf 999881586957139990) (lf 614411)) (node (lf 1966257) (lf 954862084163272756) (lf 1966257) (lf 1966257)) (node (lf 1531270608053633044) (lf 9371981942711529554020) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905573990584) (lf 138004682096744) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 954862087519248516) (lf 918820092333621276) (lf 1071944679626948640) (lf 954862087519248516)) (node (lf 136351858475188) (lf 12483035194) (lf 136351858475188) (lf 136351858475188)) (node (lf 1794139) (lf 1103503963892465676) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 7674593206973476683784) (lf 3522841) (lf 3522841))) (node (node (lf 88521223348365) (lf 15435874344) (lf 936839988938145830) (lf 88521223348365)) (node (lf 8412670172896167502018) (lf 126458199326806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1603336999258325028) (lf 1130500274231050272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 6272586616372495335436) (lf 3211591) (lf 3211591))) (node (node (lf 57727112241161) (lf 7379535393577343860780) (lf 111057654333510) (lf 57727112241161)) (node (lf 1495239061920104460) (lf 9371909871923351961676) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 69826438324271) (lf 1103489672657010736) (lf 69826438324271) (lf 69826438324271)) (node (lf 3539315) (lf 6789122476433113088020) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548883) (lf 125351036780555) (lf 8191183112428646236180) (lf 548883)) (node (lf 90068884532267570048622602) (lf 963864884700430380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898083468) (lf 9150611997831264501844) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507191877809) (lf 134702925660222) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 647185) (lf 981870486713860124) (lf 7453250302382673575962) (lf 647185)) (node (lf 11363446580124630417428) (lf 1035926877456089140) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48934106488855) (lf 1130491476527284232) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040505) (lf 6124994647185017716744) (lf 1040505) (lf 1040505))) (node (node (lf 3825377289) (lf 9371972895929856196636) (lf 936845484885409828) (lf 3825377289)) (node (lf 69823216672815) (lf 9371927876426256826426) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832853149) (lf 1130517865612050452) (lf 14832853149) (lf 14832853149)) (node (lf 3326247) (lf 7674728314962298044424) (lf 3326247) (lf 3326247))) (node (node (lf 1318945) (lf 116554675683368) (lf 1071953475719970864) (lf 1318945)) (node (lf 57730333745223) (lf 131956697071716) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129454243941) (lf 134702522892324) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391829) (lf 7453232280287582666764) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 1080962874132037643) (lf 7231844335302459260950) (lf 2483134469)) (node (lf 97318390292621) (lf 819754094670823476) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901283135817486237712) (lf 9372026971011221946454) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007251) (lf 1103500669115629636) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 98966515908636) (lf 6494001599448057430048) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 125356540198966) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106603593) (lf 1103496267042521096) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 6272613635771236352008) (lf 3514795) (lf 3514795))) (node (node (lf 10404369013426366930954) (lf 1116987273641295912) (lf 999910174259494948) (lf 10404369013426366930954)) (node (lf 15235326147) (lf 125357748158536) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612375) (lf 137998776188950) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260721) (lf 999873891047030792) (lf 3260721) (lf 3260721))) (node (node (lf 55528357437477) (lf 136347495694376) (lf 7674755362948341383224) (lf 55528357437477)) (node (lf 114912455598217) (lf 954873078608461896) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 1130500274633703462) (lf 66528037642313) (lf 66528037642313)) (node (lf 3514795) (lf 909804095509413900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134925950981) (lf 868363) (lf 7453250300183650320406) (lf 40134925950981)) (node (lf 7449468967) (lf 900818887963639860) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1117018059967332448) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 1130525565817438282) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626131) (lf 109961632350236) (lf 7231952427191074488352) (lf 99516339626131)) (node (lf 3825655861) (lf 9371927874227233570870) (lf 3825655861) (lf 3825655861)) (node (lf 6510288969) (lf 1130494775330652172) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 74771488604168) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 12482723880) (lf 8191183122324250886182) (lf 15944730714125)) (node (lf 117111747289283) (lf 117661971955796) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181492323) (lf 137999044624410) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 8191020978444014092300) (lf 3506491) (lf 3506491))) (node (node (lf 126456052375714) (lf 1144050653250650152) (lf 972885277557702724) (lf 126456052375714)) (node (lf 120410282221763) (lf 8855473093253559795784) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906676909) (lf 134701583482922) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 7674521155976508391444) (lf 3506539) (lf 3506539)))) (node (node (node (lf 42334217805837) (lf 125351037239307) (lf 8191291199919214952470) (lf 42334217805837)) (node (lf 3959873587) (lf 963869282746941492) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530389) (lf 9150666049822886068324) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056429) (lf 630578717038575624) (lf 2056429) (lf 2056429))) (node (node (lf 12282159251) (lf 8412670146501176623132) (lf 999887085186564128) (lf 12282159251)) (node (lf 34638576050203) (lf 131953878499386) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 1130485979774369812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 8781397851398063046664) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 17046683688) (lf 792726997603581994) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 139652339056726) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134155788370116) (lf 1130507970812559392) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342663) (lf 693631313126834188) (lf 3342663) (lf 3342663))) (node (node (lf 31338833158153) (lf 116559775957036) (lf 114356189265990) (lf 31338833158153)) (node (lf 130306155323595) (lf 112157300359244) (lf 130306155323595) (lf 130306155323595)) (node (lf 16108085478) (lf 1103500667773452336) (lf 16108085478) (lf 16108085478)) (node (lf 3473785) (lf 7453205263087864905748) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 11543085063) (lf 909808493555925012) (lf 1335429)) (node (lf 11544125602) (lf 1116987273641721900) (lf 11544125602) (lf 11544125602)) (node (lf 5302214727) (lf 981902373625217110) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367919390896) (lf 1130517868430622782) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214731789) (lf 6641602571436743295004) (lf 7674638252865355120666) (lf 2214731789)) (node (lf 134152768102578) (lf 8043618185729653817398) (lf 134152768102578) (lf 134152768102578)) (node (lf 103367511432038939215151126) (lf 1130496974085505032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991329) (lf 7231799291609604079624) (lf 991329) (lf 991329))) (node (node (lf 5973155873) (lf 1144000075715657756) (lf 972878680487821348) (lf 5973155873)) (node (lf 11732696719070832541742) (lf 1026922976736215098) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 995415378645057692) (lf 1130534358286712852) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3195179) (lf 909801896486158344) (lf 3195179) (lf 3195179))) (node (node (lf 1335331) (lf 117654187327528) (lf 855785088968278072) (lf 1335331)) (node (lf 57729796874309) (lf 131956831289446) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 138001863180324) (lf 66528037642343) (lf 66528037642343)) (node (lf 3539285) (lf 8191120057635816423436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 102261024309255) (lf 7969714098252183502870) (lf 9463472261)) (node (lf 129754184655018) (lf 112162266251316) (lf 129754184655018) (lf 129754184655018)) (node (lf 14027423944) (lf 119853881753690) (lf 14027423944) (lf 14027423944)) (node (lf 2056371) (lf 1130534361507938372) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 8855247889082935050268) (lf 8191102054232423186464) (lf 14161191059)) (node (lf 105015777091751) (lf 136351656640566) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526963769431) (lf 1130525561388253192) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 720650711867850760) (lf 3211529) (lf 3211529))) (node (node (lf 14698127515) (lf 981883680853491752) (lf 6789167522324991524902) (lf 14698127515)) (node (lf 1613893) (lf 136352864600136) (lf 1613893) (lf 1613893)) (node (lf 139652943790294) (lf 1130525562327777302) (lf 139652943790294) (lf 139652943790294)) (node (lf 3391797) (lf 5903624713299868942348) (lf 3391797) (lf 3391797))) (node (node (lf 88253503491431971867082756) (lf 1080989262411497512) (lf 936849884542795832) (lf 88253503491431971867082756)) (node (lf 114362699776136) (lf 9150548940839411433544) (lf 114362699776136) (lf 114362699776136)) (node (lf 108807751488355205487820872) (lf 1130507971215212582) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3457381) (lf 7674755338759085572108) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1122436) (lf 109958276907019) (lf 792716004769005590) (lf 1122436)) (node (lf 11215841098488869093392) (lf 8043699249423435006004) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134419) (lf 1117019159478976608) (lf 14430134419) (lf 14430134419)) (node (lf 7986798647) (lf 134704133898320) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670533) (lf 10469769244) (lf 7969822190140798730272) (lf 117108525670533)) (node (lf 8120639543) (lf 9150611981338590085174) (lf 8120639543) (lf 8120639543)) (node (lf 136903762043093) (lf 1130504670935449612) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 74773770305544) (lf 3227927) (lf 3227927))) (node (node (lf 1279038238836817932) (lf 1144016568389681192) (lf 8191210143922015158310) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 126458065109076) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007363) (lf 1130525562596212762) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 675616912335618060) (lf 3244351) (lf 3244351))) (node (node (lf 31338833174565) (lf 810742497369554988) (lf 7969930296323065118788) (lf 31338833174565)) (node (lf 119860459299010) (lf 1117002666804592712) (lf 119860459299010) (lf 119860459299010)) (node (lf 62129856929895) (lf 1130522265135022122) (lf 62129856929895) (lf 62129856929895)) (node (lf 3309935) (lf 7010456383720266088468) (lf 3309935) (lf 3309935)))) (node (node (node (lf 95118293049477) (lf 125351439925259) (lf 6125039693076896153626) (lf 95118293049477)) (node (lf 12148170915) (lf 981883681256456244) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237781) (lf 9150666050922397696102) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 5903624711100845686792) (lf 1941725) (lf 1941725))) (node (node (lf 2214780949) (lf 9371900838335818137628) (lf 909818389160312868) (lf 2214780949)) (node (lf 105015911276715) (lf 9150485882748046737466) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439179) (lf 134700106809364) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490077) (lf 7674638242969750470664) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489035404) (lf 1026930672914726952) (lf 7969822195638356869162) (lf 990879889489035404)) (node (lf 98531217785703672605851654) (lf 14630600794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616135) (lf 1103496268653133856) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 6789122472035066576908) (lf 3195211) (lf 3195211))) (node (node (lf 57728186064937) (lf 125355869110316) (lf 1071978764487606342) (lf 57728186064937)) (node (lf 121510062301381) (lf 9150621000632472748108) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 1130534360165761072) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 765693303332306964) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 1080949679992307723) (lf 6789149498030877360148) (lf 286725)) (node (lf 89464347826477860678565896) (lf 139649520484396) (lf 999913473465630800) (lf 89464347826477860678565896)) (node (lf 121509793800333) (lf 8412679184486756958292) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856716849) (lf 1103500668310323256) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112160656171140) (lf 1144046255204073483) (lf 720660607472500762) (lf 112160656171140)) (node (lf 12550824099) (lf 98963160825908) (lf 12550824099) (lf 12550824099)) (node (lf 9002984002601856041108) (lf 1103458883646619656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523604031) (lf 7231790284410349322248) (lf 8523604031) (lf 8523604031))) (node (node (lf 3825475607) (lf 9150566931048665137180) (lf 1071947978161569828) (lf 3825475607)) (node (lf 1126004372998013082) (lf 963872581281824826) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 1103478675661520916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 7969822176946659196936) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 954875276826345512) (lf 909820590197129258) (lf 1269911)) (node (lf 44535120453701) (lf 15435874400) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 137999447556128) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490125) (lf 7674566187574735667212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106663500726404) (lf 94565113888779) (lf 8191291198819703324692) (lf 106663500726404)) (node (lf 26941055131685) (lf 1035922479409578028) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1080981565830070358) (lf 7449862223) (lf 7449862223)) (node (lf 974899) (lf 134702925938750) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 7822194192156302082076) (lf 1071941381092065306) (lf 5435957257)) (node (lf 34638441930791) (lf 9371783759039157452854) (lf 34638441930791) (lf 34638441930791)) (node (lf 122060287959250) (lf 1103486371437723656) (lf 122060287959250) (lf 122060287959250)) (node (lf 3227907) (lf 5903651732698609958920) (lf 3227907) (lf 3227907))) (node (node (lf 10330573028833030733832) (lf 900814488306286632) (lf 107759119400996) (lf 10330573028833030733832)) (node (lf 139650796044470) (lf 1116994970223198266) (lf 139650796044470) (lf 139650796044470)) (node (lf 52232909938767) (lf 1130494776001740822) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 1071931485487415304) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 119853210615848) (lf 7674728341350577111096) (lf 12013854883)) (node (lf 57730333810761) (lf 17046683754) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731273269289) (lf 134704670638116) (lf 57731273269289) (lf 57731273269289)) (node (lf 3359067) (lf 792710507210866700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 13690830859) (lf 82470351699990) (lf 13221666949)) (node (lf 3288719399) (lf 125356405981236) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 1035947768177016922) (lf 5839167571) (lf 5839167571)) (node (lf 2040053) (lf 134704670638150) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 8191120068630932701216) (lf 14161240211)) (node (lf 105015642742935) (lf 9150539923744552026166) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 720650714149552136) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 1116991671687872552) (lf 792724800862027814) (lf 14698111123)) (node (lf 55531042086981) (lf 13690994764) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 137999044345882) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 6789068428839538032652) (lf 3359031) (lf 3359031))) (node (node (lf 88859811084653856798556166) (lf 1117019159478976552) (lf 909831583300108350) (lf 88859811084653856798556166)) (node (lf 50032947060803) (lf 1035937872303882312) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 137999850209318) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3228009) (lf 8781587004781436207116) (lf 3228009) (lf 3228009)))) (node (node (node (lf 106507) (lf 116555346771979) (lf 7674728322658879438870) (lf 106507)) (node (lf 16107577516) (lf 7896161325630509187124) (lf 16107577516) (lf 16107577516)) (node (lf 1531272257522516036) (lf 1035953265735155812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 134705073422430) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 954862087519248530) (lf 136349911810076) (lf 936836688792567840) (lf 954862087519248530)) (node (lf 136901614297269) (lf 116560715481146) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354006221012) (lf 1130514566540247052) (lf 136354006221012) (lf 136354006221012)) (node (lf 3408153) (lf 7231871349203642138632) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 14630469672) (lf 999890383050162214) (lf 86322065875085)) (node (lf 117111747289221) (lf 119861129461846) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727339076) (lf 1130494776672829472) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3195205) (lf 7453160222693544607756) (lf 3195205) (lf 3195205))) (node (node (lf 57727649128487) (lf 819749696624312364) (lf 936859778536783942) (lf 57727649128487)) (node (lf 42336231399437) (lf 8412670172889455689804) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 1130504673351368752) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424627) (lf 6125039689778361270292) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286731) (lf 327691) (lf 7674638249566820237332) (lf 286731)) (node (lf 58827831861283) (lf 954857685445673004) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707800064226900869260) (lf 1117009263874277460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7583965233) (lf 1130534360702631992) (lf 7583965233) (lf 7583965233))) (node (node (lf 139275) (lf 900805692213231644) (lf 6789149501329412243482) (lf 139275)) (node (lf 31339638464533) (lf 8855464075059188760628) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1130485978969063432) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204511707326) (lf 5682272789415183171592) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 5973155863) (lf 1116978477548699676) (lf 93465468026916) (lf 5973155863)) (node (lf 34638576148527) (lf 8486484160886587736122) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956382669815962) (lf 1130507970007253012) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227943) (lf 855758702970912776) (lf 3227943) (lf 3227943))) (node (node (lf 1826967) (lf 1080976068271767592) (lf 8781505959779352690736) (lf 1826967)) (node (lf 48933703852103) (lf 17046683744) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503999142) (lf 138000118136868) (lf 15503999142) (lf 15503999142)) (node (lf 3244369) (lf 909804095509135372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 98962489376779) (lf 6272613643467817746454) (lf 2483101701)) (node (lf 1351106279510458404) (lf 9372026947921477763116) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 9150611998930776129622) (lf 62128917192781) (lf 62128917192781)) (node (lf 1666396739890462770) (lf 138001863196740) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 9371720694350722990108) (lf 828750296124784672) (lf 1204243)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122060220809366) (lf 134699301781512) (lf 122060220809366) (lf 122060220809366)) (node (lf 3318163) (lf 693629116385280008) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 1035922479140667432) (lf 6979895332) (lf 50031738724379)) (node (lf 5033746499) (lf 117661166649416) (lf 5033746499) (lf 5033746499)) (node (lf 12913288357932669026382) (lf 1130504671606538262) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178801) (lf 8191291192222633558024) (lf 3178801) (lf 3178801))) (node (node (lf 1017911383730471075) (lf 125351037239336) (lf 999900278654812216) (lf 1017911383730471075)) (node (lf 99135754527527676485877828) (lf 918844281589432392) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500738633) (lf 138004682096676) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539291) (lf 7453313345080875483148) (lf 3539291) (lf 3539291)))) (node (node (node (lf 319495) (lf 786439) (lf 8191102048734865047574) (lf 319495)) (node (lf 4228243499) (lf 136351522422836) (lf 4228243499) (lf 4228243499)) (node (lf 6107586579) (lf 9372063002007264231514) (lf 6107586579) (lf 6107586579)) (node (lf 8121147495) (lf 138004682096710) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704491029) (lf 8043618171436002656284) (lf 7969786161343779700768) (lf 5704491029)) (node (lf 855784546461073558) (lf 9371909859828724056118) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 1130491476795719692) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 828737101985251336) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 918834384642424872) (lf 7453313359374526644262) (lf 1286173)) (node (lf 112713432342723) (lf 131955086458956) (lf 112713432342723) (lf 112713432342723)) (node (lf 1859683) (lf 1130504671874973722) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7453151215494289850380) (lf 3359035) (lf 3359035))) (node (node (lf 127005875298467) (lf 139646433312808) (lf 1071961172301643838) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 8855464086054305038408) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177933) (lf 1130504672948715562) (lf 16175177933) (lf 16175177933)) (node (lf 3391851) (lf 675621310382129172) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1155085) (lf 119853881704455) (lf 1071939182068809750) (lf 1155085)) (node (lf 1466419) (lf 8855392017465150701620) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1080989262411546724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089211) (lf 5460866824533992112136) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 8412634117704157593628) (lf 909815092638990368) (lf 1237015)) (node (lf 16644513974) (lf 125356808634426) (lf 16644513974) (lf 16644513974)) (node (lf 52232909840411) (lf 1130525561656688652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7969741112153366380552) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682645) (lf 868392) (lf 999890383721447462) (lf 121506840682645)) (node (lf 7822338331541218279556) (lf 14362165334) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603338648727093284) (lf 1103483074513403936) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227975) (lf 6789095450437302304780) (lf 3227975) (lf 3227975))) (node (node (lf 31339370061861) (lf 9371783753541599313964) (lf 1071967769371164742) (lf 31339370061861)) (node (lf 1495237412451287052) (lf 8486484170782192386124) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 134701986136112) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3252619) (lf 7010483405318030360596) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 126450682626059) (lf 828743702276407316) (lf 548899)) (node (lf 90068884532267569981440010) (lf 9371909854331165917228) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 132507057660081) (lf 138001460543550) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 1026906483658653724) (lf 7674611231267590848538) (lf 385035)) (node (lf 1387137825643986964) (lf 1116991671688314932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 47834326425623) (lf 134699301502984) (lf 47834326425623) (lf 47834326425623)) (node (lf 1040497) (lf 6272568599774962565128) (lf 1040497) (lf 1040497))) (node (node (lf 5973155861) (lf 1035913683316555804) (lf 972874282441244708) (lf 5973155861)) (node (lf 1432179320012849198) (lf 1116994970223116346) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14832804045) (lf 1103500665894404116) (lf 14832804045) (lf 14832804045)) (node (lf 3408169) (lf 7969876220142187741192) (lf 3408169) (lf 3408169))) (node (node (lf 6509830173) (lf 1026937269984591912) (lf 7969930285327948841008) (lf 6509830173)) (node (lf 48933166964745) (lf 136354743648356) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500755045) (lf 134702925594660) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 7674593209172499939340) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 720658408449245206) (lf 4630618117)) (node (lf 130303739125901) (lf 837768493180338228) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298454544) (lf 9372062999808240975958) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007219) (lf 1103503967650562116) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 810733701276532764) (lf 6789149504627947126816) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 126456051843126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882133) (lf 1130517864806744072) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 6789122469836043321352) (lf 3547567) (lf 3547567))) (node (node (lf 10404369013426299748362) (lf 1144008871808172072) (lf 114356189265956) (lf 10404369013426299748362)) (node (lf 14161633475) (lf 126457259802696) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 1130514567211335702) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 1071931485487693832) (lf 3309873) (lf 3309873))) (node (node (lf 55528894308389) (lf 139646433230888) (lf 7969903268128231079992) (lf 55528894308389)) (node (lf 119310502109321) (lf 9150539933640156676168) (lf 119310502109321) (lf 119310502109321)) (node (lf 66528037642281) (lf 1103483074916057126) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375461) (lf 936825693676290060) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899086345) (lf 16107044875) (lf 765694407004733462) (lf 4899086345)) (node (lf 7449600047) (lf 900818888634728500) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1144039658134208608) (lf 14295916691) (lf 14295916691)) (node (lf 8523800663) (lf 138002266128458) (lf 8523800663) (lf 8523800663))) (node (node (lf 117108525670547) (lf 112160655638556) (lf 828750297064472608) (lf 117108525670547)) (node (lf 66524279136309) (lf 1026920777310273590) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 1130496974353940492) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 936823494652755976) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 1026922976333217832) (lf 828753597881057318) (lf 18143888187405)) (node (lf 125907840311491) (lf 119860995244116) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 666609717644263436) (lf 3522875) (lf 3522875))) (node (node (lf 15436529831) (lf 98967589650476) (lf 107759119417412) (lf 15436529831)) (node (lf 119860459299010) (lf 9150620998433449492552) (lf 119860459299010) (lf 119860459299010)) (node (lf 15906480301) (lf 138000118366250) (lf 15906480301) (lf 15906480301)) (node (lf 3539307) (lf 675621314945531924) (lf 3539307) (lf 3539307)))) (node (node (node (lf 80999653353768227677749252) (lf 7114326027) (lf 936831192845123606) (lf 80999653353768227677749252)) (node (lf 3691405331) (lf 963869283418030132) (lf 3691405331) (lf 3691405331)) (node (lf 121510330785941) (lf 9372026978707803340900) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 6272523563778688778248) (lf 2056413) (lf 2056413))) (node (node (lf 118209782145171) (lf 954848890023739420) (lf 792724797103849508) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 136351925076026) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 1130488178797658132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375389) (lf 6494019600652427411464) (lf 3375389) (lf 3375389))) (node (node (lf 990879889489084564) (lf 918844280247222312) (lf 7674638261661448142890) (lf 990879889489084564)) (node (lf 8412670172896167501956) (lf 14630518874) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1099008066820260036) (lf 1130511269347491872) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408201) (lf 7453178237092054122508) (lf 3408201) (lf 3408201))) (node (node (lf 57728185999397) (lf 117659287601196) (lf 1071971067906097222) (lf 57728185999397)) (node (lf 114912724082829) (lf 1117004865827766348) (lf 114912724082829) (lf 114912724082829)) (node (lf 17047617775) (lf 1103503966308384816) (lf 17047617775) (lf 17047617775)) (node (lf 3539321) (lf 7674566191972782178324) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 11543085067) (lf 936830091722801172) (lf 1597573)) (node (lf 12483657899) (lf 1144008871808598060) (lf 12483657899) (lf 12483657899)) (node (lf 6375989323) (lf 9150566962934502342742) (lf 6375989323) (lf 6375989323)) (node (lf 132507124760752) (lf 1103500668712976446) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 3288473613) (lf 6715389547731715719196) (lf 7453340374375221149722) (lf 3288473613)) (node (lf 1098979476296319124) (lf 837769592691966006) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511405016791359471638) (lf 1103478674856214536) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 925793) (lf 675614715594063880) (lf 925793) (lf 925793))) (node (node (lf 5973155849) (lf 9150666010240467468316) (lf 101162049536036) (lf 5973155849)) (node (lf 12819325111) (lf 9150611983537613340730) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 1130488178931875862) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 936823494653034504) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 1026938369496236072) (lf 8191210153817619808312) (lf 2617548835)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 16844898340) (lf 62129454243913) (lf 62129454243913)) (node (lf 3359063) (lf 765688909446594572) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 102261024309259) (lf 720658410730946582) (lf 10000343173)) (node (lf 1062946280693907596) (lf 116560312827956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131955422757064) (lf 1117012562409160794) (lf 131955422757064) (lf 131955422757064)) (node (lf 1859795) (lf 134703730999366) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 9150395794262824747036) (lf 747685506053357600) (lf 10403111059)) (node (lf 105015777091735) (lf 139650191573046) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510288983) (lf 134699302060040) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 7453205256490795139080) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 98962489376808) (lf 7969759143044550311974) (lf 102814874558611)) (node (lf 55531042021443) (lf 139651399532616) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018385) (lf 137998776467478) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424565) (lf 666609713080860684) (lf 3424565) (lf 3424565))) (node (node (lf 88255274378863047984037892) (lf 1117018059967332392) (lf 972878681561825336) (lf 88255274378863047984037892)) (node (lf 118760746287240) (lf 9371909869724328706120) (lf 118760746287240) (lf 118760746287240)) (node (lf 108807456308923179341512744) (lf 1130511269750145062) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506533) (lf 8191264172823892541452) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13422895236) (lf 1080973869248479243) (lf 7674674279463350894614) (lf 13422895236)) (node (lf 91882494582086001678942224) (lf 8412634130898297126964) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569923) (lf 1144040757645852768) (lf 14698569923) (lf 14698569923)) (node (lf 7986667575) (lf 138002668781648) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136348821) (lf 125354795368476) (lf 828750299346173984) (lf 117110136348821)) (node (lf 3825639465) (lf 9150620988537844842550) (lf 3825639465) (lf 3825639465)) (node (lf 136903762043081) (lf 1130507969470382092) (lf 136903762043081) (lf 136903762043081)) (node (lf 3277079) (lf 1071931485487136776) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305586188) (lf 13422362664) (lf 855775195645329446) (lf 1279039888305586188)) (node (lf 125908377215173) (lf 14227947604) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 137999044902938) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 6272568601973985820684) (lf 3277119) (lf 3277119))) (node (node (lf 22542605918217) (lf 810742498040643628) (lf 8191291225207982391364) (lf 22542605918217)) (node (lf 14631395522) (lf 1144024264971468872) (lf 14631395522) (lf 14631395522)) (node (lf 69826572574827) (lf 1130525563669954602) (lf 69826572574827) (lf 69826572574827)) (node (lf 3342703) (lf 7231817312605183361044) (lf 3342703) (lf 3342703)))) (node (node (node (lf 112710479093893) (lf 1080989262411497483) (lf 6272613645666841002010) (lf 112710479093893)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 9372063008604333998182) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329968348) (lf 666607514057605128) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1543675913) (lf 963856088607408156) (lf 936839987327189028) (lf 1543675913)) (node (lf 105015911276699) (lf 918836585679126586) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 137998641692692) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522845) (lf 7969786148149640167432) (lf 3522845) (lf 3522845))) (node (node (lf 1319067) (lf 1035937872303685672) (lf 8781505956480817807402) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 131956025983066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616103) (lf 1130517866417356832) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 7010483400919983849484) (lf 3260747) (lf 3260747))) (node (node (lf 57727649128457) (lf 126455380754476) (lf 130849266532422) (lf 57727649128457)) (node (lf 130306155323589) (lf 1144026463994724428) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 1103486374658949176) (lf 62129856913489) (lf 62129856913489)) (node (lf 3383707) (lf 792714901499183124) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 94560953106439) (lf 7674593213570546450452) (lf 548869)) (node (lf 1400875) (lf 900814489917128748) (lf 1071971067906293840) (lf 1400875)) (node (lf 130305886822541) (lf 9150548947436481200212) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161873) (lf 1103503966845255736) (lf 7584161873) (lf 7584161873))) (node (node (lf 112161729912964) (lf 774704900767809564) (lf 7674566195271317061658) (lf 112161729912964)) (node (lf 12550824083) (lf 1116991671688233012) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 1130480481410842632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826438225983) (lf 666607516339306504) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959255) (lf 9371927859933582409756) (lf 882798990016725028) (lf 5972959255)) (node (lf 1126002723126591642) (lf 9150548933142830039098) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 1103483073708097556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227941) (lf 828737105206640648) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 981896874993221672) (lf 828759093157494832) (lf 1564827)) (node (lf 48933166964805) (lf 868448) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143526567) (lf 1130534359092019232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539277) (lf 8191075021639542636556) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1089541) (lf 1080958476085461003) (lf 936830093333495828) (lf 1089541)) (node (lf 26941055131661) (lf 8855473077860397006892) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 1117010363385905238) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 138001460822078) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 7895981168451274506268) (lf 936833391868379162) (lf 3288604689)) (node (lf 34638441930775) (lf 109963377180726) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917878962176150) (lf 1130507969201946632) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3252619) (lf 6272586614173472079880) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 954857684640038952) (lf 111055641034788) (lf 1269787)) (node (lf 1597507) (lf 1144016568390074426) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 1130496975025029142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 7674755336560062316552) (lf 3457325) (lf 3457325))) (node (node (lf 15235080355) (lf 1035947767908483112) (lf 909828284765225016) (lf 15235080355)) (node (lf 48933703852041) (lf 136355548954736) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642341) (lf 138003608223780) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440987) (lf 8781442889593360089100) (lf 3440987) (lf 3440987)))) (node (node (node (lf 882786900221427845) (lf 14227767307) (lf 6789149499130388987926) (lf 882786900221427845)) (node (lf 4228259887) (lf 126455917625396) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 9150621008329054142554) (lf 6107603027) (lf 6107603027)) (node (lf 2007269) (lf 138003608223814) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 102265050841116) (lf 7231916398394055458848) (lf 7748434236364146507923)) (node (lf 855785096552530086) (lf 963870382258569270) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526963769429) (lf 1130485979237498892) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 747672307484622856) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 1144013269854748712) (lf 7010591501604692099110) (lf 14698373275)) (node (lf 97926090784102505085681668) (lf 125358016593996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338081) (lf 1130494776270176282) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 7010429357724455305228) (lf 3408183) (lf 3408183))) (node (node (lf 88859811120682653817520134) (lf 1144040757645852712) (lf 104460584534078) (lf 88859811120682653817520134)) (node (lf 58829979623499) (lf 1117002666804510792) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630363545428901930) (lf 1130534359494672422) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3309929) (lf 1071933684510949388) (lf 3309929) (lf 3309929)))) (node (node (node (lf 221195) (lf 1080980466318344203) (lf 909809593067552790) (lf 221195)) (node (lf 16107577516) (lf 954862083492184116) (lf 16107577516) (lf 16107577516)) (node (lf 1531272257522515988) (lf 8855473108646722584676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712106200) (lf 138003608305758) (lf 16712106200) (lf 16712106200))) (node (node (lf 954862087049461892) (lf 139648446742556) (lf 999887084515278880) (lf 954862087049461892)) (node (lf 12416630964) (lf 117660227125306) (lf 12416630964) (lf 12416630964)) (node (lf 136354006221000) (lf 1103496267310956556) (lf 136354006221000) (lf 136354006221000)) (node (lf 3424537) (lf 747672309632122888) (lf 3424537) (lf 3424537))) (node (node (lf 121506572230805) (lf 786472) (lf 91266445000742) (lf 121506572230805)) (node (lf 125907840311429) (lf 14362083414) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603338648727339044) (lf 1130496975696117792) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342661) (lf 7674521151578461880332) (lf 3342661) (lf 3342661))) (node (node (lf 31338833174537) (lf 9371765739143089799212) (lf 972888576092618822) (lf 31338833174537)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324327) (lf 1103486374122078256) (lf 69826438324327) (lf 69826438324327)) (node (lf 3473779) (lf 6272613642368306118676) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548875) (lf 112155286634507) (lf 792714905257377812) (lf 548875)) (node (lf 90067113590792198824411146) (lf 9150539918246993887276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898132620) (lf 1144030862041153620) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 1103489673596534846) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 139271) (lf 954848888546983964) (lf 7453232287984164061210) (lf 139271)) (node (lf 1387139475112869924) (lf 9150611980239078457396) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 52232775721031) (lf 1130488177992351752) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204511576254) (lf 5903633718300100444168) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 2214764553) (lf 1144000075715575836) (lf 828759092217905188) (lf 2214764553)) (node (lf 69823216705591) (lf 981886980462428218) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853205) (lf 1130511268542185492) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 8781505937789120135176) (lf 3260711) (lf 3260711))) (node (node (lf 1827007) (lf 1117004865827602472) (lf 909823886718713904) (lf 1827007)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973802150) (lf 134701985955876) (lf 15973802150) (lf 15973802150)) (node (lf 3342673) (lf 76972793561100) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 1026919677798285323) (lf 6493974572352735019030) (lf 4630585349)) (node (lf 1351106279510458380) (lf 9372062976718496792620) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 9371972927815693402198) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056437) (lf 1130514570298343492) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 6715425576528734748700) (lf 972865486348124192) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 119858981978166) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 137997836664840) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 720650709586149384) (lf 3350935) (lf 3350935))) (node (node (lf 10404224881745549475850) (lf 94565113888808) (lf 130849266253860) (lf 10404224881745549475850)) (node (lf 13624713411) (lf 119860189937736) (lf 13624713411) (lf 13624713411)) (node (lf 12913288357932668993614) (lf 1130507970141470742) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211569) (lf 936823496263729160) (lf 3211569) (lf 3211569))) (node (node (lf 55528088969251) (lf 7114326056) (lf 101162049650744) (lf 55528088969251)) (node (lf 99135754527527676485861384) (lf 918844282260521032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500738601) (lf 1130496976098770982) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277151) (lf 7674674273965792755724) (lf 3277151) (lf 3277151)))) (node (node (node (lf 581639) (lf 786443) (lf 747680008495218710) (lf 581639)) (node (lf 7449468971) (lf 139650057355316) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 1035953265466703968) (lf 14430150867) (lf 14430150867)) (node (lf 8121147479) (lf 1130517869235929162) (lf 8121147479) (lf 8121147479))) (node (node (lf 5704687637) (lf 837755299040804892) (lf 8191147090228696973344) (lf 5704687637)) (node (lf 1515577) (lf 8486484158687564480566) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 134699569938444) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 855758700152127496) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 1116992771199516712) (lf 7674674288259443916838) (lf 18143888236565)) (node (lf 117111478853827) (lf 136353133035596) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7674512144379207122956) (lf 3391803) (lf 3391803))) (node (node (lf 12215181474) (lf 1117024657037197352) (lf 909834881834991684) (lf 12215181474)) (node (lf 99740291233317385855918090) (lf 9150611991234194735176) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177901) (lf 1130507971483648042) (lf 16175177901) (lf 16175177901)) (node (lf 3441003) (lf 7231799298206673846292) (lf 3441003) (lf 3441003)))) (node (node (node (lf 42333143965709) (lf 119853881704459) (lf 7674755344256643710998) (lf 42333143965709)) (node (lf 3691421747) (lf 9150539922645040398388) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237843) (lf 1117018059967381604) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056411) (lf 5682227753418909384712) (lf 2056411) (lf 2056411))) (node (node (lf 5838921751) (lf 9150503880653881835548) (lf 936836690403262496) (lf 5838921751)) (node (lf 16644513972) (lf 126456320278586) (lf 16644513972) (lf 16644513972)) (node (lf 1558297154224275530) (lf 1130534357749841932) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 8191102041038283653128) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682637) (lf 16107044904) (lf 8781650069469870669862) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 131955757547606) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099008066820260036) (lf 1130504672277626912) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743))) (node (node (lf 26940786647049) (lf 109962706092076) (lf 972891874627551302) (lf 26940786647049)) (node (lf 114912724082885) (lf 1026932871938179148) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735783) (lf 138000521019440) (lf 140203907735783) (lf 140203907735783)) (node (lf 3408249) (lf 7231844334202947633172) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911853579) (lf 7674728321559367811092) (lf 77978150488493595035746308)) (node (lf 102815948431523) (lf 981879283881033772) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 981902372954128470) (lf 5436465223) (lf 5436465223)) (node (lf 132507124990160) (lf 1130514569895690302) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 9961593105863934033926) (lf 1035913683047612444) (lf 8191120065332397817882) (lf 9961593105863934033926)) (node (lf 1387139475112755220) (lf 1144013269855191092) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232641372183) (lf 137997836386312) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040481) (lf 6789077433839769534472) (lf 1040481) (lf 1040481))) (node (node (lf 3825475593) (lf 9371981903129110954012) (lf 96764002959396) (lf 3825475593)) (node (lf 1432213954964701230) (lf 1144016568389992506) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14832803997) (lf 1103503964429336596) (lf 14832803997) (lf 14832803997)) (node (lf 3457321) (lf 8191237149027105013768) (lf 3457321) (lf 3457321))) (node (node (lf 1297089471455658000) (lf 1117009263874179112) (lf 936845486496284720) (lf 1297089471455658000)) (node (lf 57729259986953) (lf 139653278580836) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498697) (lf 138001460477988) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473749) (lf 765688907164893196) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 100062001020939) (lf 7453205264187376533526) (lf 4630683653)) (node (lf 130304007577741) (lf 9150422829054728552500) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579145) (lf 1026940568519573594) (lf 132505178579145) (lf 132505178579145)) (node (lf 2056419) (lf 1130525565414785092) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 8412526031313100505116) (lf 7453232291282698944544) (lf 10403094675)) (node (lf 101717107957927) (lf 12214681654) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1103500665089097736) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 7010483398720960593928) (lf 3383707) (lf 3383707))) (node (node (lf 10537361555) (lf 12080021544) (lf 122052770775076) (lf 10537361555)) (node (lf 15235375299) (lf 13422641224) (lf 15235375299) (lf 15235375299)) (node (lf 17114587355) (lf 1130517865746268182) (lf 17114587355) (lf 17114587355)) (node (lf 3326257) (lf 5534689831825006821388) (lf 3326257) (lf 3326257))) (node (node (lf 55528088969221) (lf 1035953265466703912) (lf 909828286778523704) (lf 55528088969221)) (node (lf 119311039013001) (lf 8043744296414825070664) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129453998121) (lf 1130504672680280102) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391845) (lf 972854491232124940) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4899282953) (lf 16643981323) (lf 792716002487304214) (lf 4899282953)) (node (lf 1450033) (lf 8855337974269622157364) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 126450951569504) (lf 14698602707) (lf 14698602707)) (node (lf 8523800631) (lf 1130534361910591562) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 116558702215196) (lf 7453313356075991760928) (lf 117110136283283)) (node (lf 3825655849) (lf 1116992771199860790) (lf 3825655849) (lf 3825655849)) (node (lf 8120901705) (lf 1130500272888872972) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 972852292208590856) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 1035930175722176552) (lf 8781478932684030279718) (lf 1279039888305635348)) (node (lf 125908377182403) (lf 14227865684) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1130517866014703642) (lf 15369789635) (lf 15369789635)) (node (lf 3162431) (lf 8781316788803793485836) (lf 3162431) (lf 3162431))) (node (node (lf 126456052375714) (lf 7822230229749414133804) (lf 1071964470836248644) (lf 126456052375714)) (node (lf 13691871426) (lf 9371981927318366765128) (lf 13691871426) (lf 13691871426)) (node (lf 1080994217999302828) (lf 1130514568553513002) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3244399) (lf 6125012668180596998164) (lf 3244399) (lf 3244399)))) (node (node (node (lf 81000833945388945089052676) (lf 131948912312331) (lf 972859989864153110) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 9150548929844295155764) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1080990361923174502) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007277) (lf 6493884492663606050824) (lf 2007277) (lf 2007277))) (node (node (lf 14429905047) (lf 8855392004271011168284) (lf 828753594659684388) (lf 14429905047)) (node (lf 1414164371814629402) (lf 139650460008506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610379350227) (lf 1103469879568367636) (lf 122610379350227) (lf 122610379350227)) (node (lf 3440925) (lf 7453250292487068925960) (lf 3440925) (lf 3440925))) (node (node (lf 990879889489084556) (lf 954873077803057192) (lf 792726999885283370) (lf 990879889489084556)) (node (lf 56630687899719) (lf 125358956118106) (lf 56630687899719) (lf 56630687899719)) (node (lf 134156258156740) (lf 137999447277600) (lf 134156258156740) (lf 134156258156740)) (node (lf 3490121) (lf 7674539165976971395084) (lf 3490121) (lf 3490121))) (node (node (lf 57727112224777) (lf 119858310889516) (lf 118754235842630) (lf 57727112224777)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654084813030) (lf 1130525564072607792) (lf 139654084813030) (lf 139654084813030)) (node (lf 3187075) (lf 8191075026037589147668) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 918828887084204043) (lf 81370840350740) (lf 1335443)) (node (lf 102266125508770) (lf 8855464070661142249516) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731147) (lf 9371927891819419615318) (lf 7449731147) (lf 7449731147)) (node (lf 132506990543024) (lf 1130522266477199422) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5435957261) (lf 94568469331996) (lf 855768598575562778) (lf 5435957261)) (node (lf 134152566751380) (lf 8486340043499488362550) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110882003) (lf 1130500272620437512) (lf 122610110882003) (lf 122610110882003)) (node (lf 3187075) (lf 7674521149379438624776) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028833030750228) (lf 810742494416699432) (lf 936853181466918948) (lf 10330573028833030750228)) (node (lf 140200551866551) (lf 1035930175990972474) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690034775) (lf 1103469879702585366) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 972852292208869384) (lf 3309867) (lf 3309867))) (node (node (lf 2885984291) (lf 1035945568885194792) (lf 855785091249979448) (lf 2885984291)) (node (lf 57730333745221) (lf 139653412798566) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129454243881) (lf 138002265882660) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408215) (lf 792710504929165324) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 102261695397895) (lf 765694402843934742) (lf 13221568645)) (node (lf 129753983303820) (lf 117659824472116) (lf 129753983303820) (lf 129753983303820)) (node (lf 16107839692) (lf 1144034160576036954) (lf 16107839692) (lf 16107839692)) (node (lf 1859763) (lf 138002265882694) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 9371756723147742019612) (lf 765699902281170976) (lf 12013723795)) (node (lf 101717107859607) (lf 918834385984782390) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426882121) (lf 137997836943368) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 7674566185375712411656) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 1026919677798285352) (lf 6789194543922755797030) (lf 120407060603027)) (node (lf 46734412161093) (lf 116561923440716) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338137) (lf 1130534358420930582) (lf 6510338137) (lf 6510338137)) (node (lf 3473717) (lf 6124985642184786214924) (lf 3473717) (lf 3473717))) (node (node (lf 1368103) (lf 1144039658134208552) (lf 999900279326097464) (lf 1368103)) (node (lf 118761216090248) (lf 981894676372734024) (lf 118761216090248) (lf 118761216090248)) (node (lf 108807751456828358694338600) (lf 137999849930790) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539301) (lf 909804097522712588) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13422895236) (lf 1026932871938015243) (lf 7969822184643240591382) (lf 13422895236)) (node (lf 11216124826914795126800) (lf 918833287144243252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 1117024657037197408) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 1130534362313244752) (lf 2039929) (lf 2039929))) (node (node (lf 117110136283269) (lf 126454307012636) (lf 882793492593016864) (lf 117110136283269)) (node (lf 66524279119913) (lf 9371981917422762115126) (lf 66524279119913) (lf 66524279119913)) (node (lf 136903762026697) (lf 1130511268005314572) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293463) (lf 6494001586253917896712) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397525) (lf 13690830888) (lf 7453367402570055188518) (lf 88521223397525)) (node (lf 117111478853765) (lf 131955623329876) (lf 117111478853765) (lf 117111478853765)) (node (lf 1035953273856082082) (lf 1130534358689366042) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 6493929530858903093260) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 8855247897879028072492) (lf 936856481612562500) (lf 57727112241189)) (node (lf 1679437) (lf 9150666034429723279432) (lf 1679437) (lf 1679437)) (node (lf 62129856929871) (lf 138000118644778) (lf 62129856929871) (lf 62129856929871)) (node (lf 3482023) (lf 693635711173345300) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552835717) (lf 131948912394251) (lf 6789122479731647971354) (lf 112711552835717)) (node (lf 12550856883) (lf 9150566944242804670516) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1117024657037197418) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087))) (node (node (lf 3825393685) (lf 9150548916650155622428) (lf 972868784883023908) (lf 3825393685)) (node (lf 105015911211163) (lf 9150503897146556252218) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 1103473178103300116) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178785) (lf 792708308187611144) (lf 3178785) (lf 3178785))) (node (node (lf 1319063) (lf 109958276907048) (lf 909820588183830570) (lf 1319063)) (node (lf 98531217821735768226848774) (lf 136354072559706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 1103500666699710496) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375437) (lf 7231844329804901122060) (lf 3375437) (lf 3375437))) (node (node (lf 57728185999369) (lf 11543593004) (lf 8191291228506517274698) (lf 57728185999369)) (node (lf 114912724033677) (lf 9150666036628746534988) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913457) (lf 1103489673193881656) (lf 62129856913457) (lf 62129856913457)) (node (lf 3506559) (lf 936830091722522644) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p32338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc2949c04d009e36fa6f2c19b044136760d081c49a1319bc9494cdb865a125c1c04a2d8b020dea515c4231bdd289e2e0832d09da0f42162c66d144e28ac2f38a2c801300249519297254a336c0c08dcd0ce219b46b38325058a04146934cdb80124a9495186750ce219b46f28181064a0b140c3817719b64acc6968d6f1b3a03ec02d803d1a114ace11392b31a4234740a8889ea56703fc0828cf9256a4aca66dccdb199a041466349419282025a6f2d2a50302379295bc48b0a754ad601e805a9bcb3794338866d1ad60c9416281051a514ace0848c92a53b19b45d48ba10bce2e6a6cecd6f0206328a4dcc66d12da25cc2ee896e8db71b6c4bfc7ed0da1256e31b858892831b5412f87358d5a1cd240dc00706f51c6631b858903a11a8e12492810096013c69943cf80ce01a46a4408f82d649ea004c009031606041e7808f039e0aec94689b8879f348c6b080fb020633f464b804100b5023e0c0818b011e35ac6948103251a327a047ca11256200241e7819f0302061c0c786730476089438c866f011e029c05586a31afa4a4c6bc4719849e01a433689410e5a1a7c36687190422206c50285e9012d2506127825a879f06040c58d271ace0f3c0828dcc879f0aec0e740098ce64ac411d8a110cde006c01181871282063c0c0808701060f741ef814d0012062c4ad4009830e066c00d8673256208ec034824f12fe012c0048d9d1a9637dc6f880b3084a13b42e083cf253a04c2379c7d90de536760f782250d46016c65846a3849e01a4337841f0b82285c108871b0d461b3c04b80a71a8213b46c140099b2235146b08da71b3e02cc0538008937326e464f81f31bc926e60f781ed194525fe33992b10476061c011866f031e062c1ee8d291a46347469a8d3b044a17042768a1692b74acc6934941803619cc958823b142218ec317927705760b140e6829b125a25044ab8d27010e0f7c011866f07ba061c958801b010605340c7818125652506496801b0ce619b431b862f138227344a085e31392186c043843707fe017c4bf857512b606e44dc495b9b36325c1c58d9c92af19c4336820912b6179c4ab492d8cda24bc49a85e712594ace6b38dcb1a9237746eb80a70492019c0598009884a13b400452b18ce238360d18220942319c4336832514224a9470682c51a7e06040828d86a55f15e41c052ab836a3082952c6710cda0aec1924a119b5a4a946e38a1103ba4ac2508cdc7255e37ec9598a11254a08cc6f0824b00d20134338866d031e39a493c80970da21a9c38692aaa5674a940c08d8701424ac69468cc0a55f36b46e3819d030e357c03392af255a029c0c08d86a55f49e40c78e68a55b091402686710cda025c36886a7064a1c3415181c2a5574a0c1518324942b28543845287a50249e494352a98fee1c22952ca110ce64a9411f52a78ff21bba952ccef142206046c3809b00ca088c338866f044236b40118033030e357c0a880750d861a7c376818f03160f747348d3f1cae02cc2768130a54719cc12052a18fee1da294fc417009e025c36686d10d3e1a9c3c4876d0862147c1bc477d8dde1aa63fc86ce801304c437786f30d461aa4367877d012e00241e6529d8de61f643be4a119422098c6fd4a11a52e378450882251b594a6e0818d3ea5331b74947c7d90e1d28563fb86b8942328449478a14942319bc31c818f031639a469f8e4d095a125c5084a158cda18e40c7818b1cd234fc72684ad092e285294bc67104394a560548e5ea5270fd41ec52918d5a1c42947c639031e062c73485270a4212b4509528d8076016a3e6c7fb0f994a2e38880970d5a1b52944c52112554a1e0c18e68a50b19c433682bd06494a0e0d081c2a503096c93fc0970e5a1fdc366527d829a053c0a88d1b19de49ee0208082a4f3108472652778ce219b419252758ce618dc317803f0ae949ce01f921ca4e319b42fc468d8bde1a323a5c64906b2145424046b58d6a1d2a931d2630e9919ae32484db0cd549be0d281a70c8549b632284df0ccd49ae0968156a4d31fbc39dc7fb0e75499e325827705394996322844f09b6037424147458ffa1d12931c7fd0e7149862238466a4bf144433e42b181de0ac23f2c7e50c59497637b87958fe21e5292dc7a50ffa1bd292cc66d0d191ba632286688d671acc37446b78d6e1e94277525789e20bdc92ac7ab0f661d4a929c79124a31ff43d2524f8c8a199a358c7a109de1ac43d3524d89e2492e31687a70fe21f92924c4990f221e763fe879ca48f19c41818305050a086a39ec7f10e79491622484f0a487007c010855ea48306ac10d523f8cba12f491ec0ef093548ee28a85d106c6102291cc44508c948de00c802106d948d691a8f2b071e3c7a91ac3a51e5e0e4c78e523384ba48c638487f70e590c1e33883068eaf091c12f83170e5a1fdc3ab43a5874a0e34791522f8ede1f6436e522d84f20a6a02ec3b700b948ae05d8460a4530ed402e52278306487a912c0b501c5488e322866aa4431fdc3c4521f996213b465d521b865e486a90ec3b300b9486e1f783d4a433175431c8633242f146433e47b78ff61eda90ac3c709e9484e31e81cf0b1948462298455004917862ef85e1012d483e0d181d6a41b147c25cc44909dd0eb625c84290759134626884bb097e2cc2268cb2d09a22d9a905c42b085e2fd21d6c3770759) (ReplayFast.packedGroup 6 0x2dc0a5814d00ee01d41ef822307b24a5c69a8d2707c6170498ecd37139a34fa98dc22304c54c660c2817d1a421e940878cf2a62f01a40328d27262b4c046635313884234ca988c17d030e0aac987c1031ae54c3624b8e14a61737a41558d288d53005c04b86a90d411c7e3d8871ea60f4c1c6af530987ba367a983c2f31bc14c161ee8df0a6071b5c1bf87738ebe1dca980c67104660872934d2690ffd4b1e96380968efb0bcc04b877d025d488604b843524421b3297fcdcb05e637a248fc0fd123d4bf60508d6099fb00ac67e52fba5ca1b1a97cc2f3041d4bd634d8bc8a5db112428f84f0a5d7147c62a52e980d2083a971c17d02f522a6146817d11514ab63398671152f088411f49af935e2a5a3a7c7fb0e9d247e0878d2091530a3449688a9030a18ec3398cf525c6043c0818cf3123e4ab469452e3830a18ec3398d6b1a4203f467c8187255b1e9416692b1254708fc1314cf583fa23d66c281031a790a361468cf5256a323c45492ad11ea24b445482bf25454ab668e8103255a350296ec78f0ebe1b2a956cd1d0c72060c6ad8d53095a125c5b652a39a9a07fc6ae52338e3e29ae3d886c8851b0a346a248f59a8e07ac6ae428d819224b4454862f0c760a7c535828d1a9a0bbc47a8c8f03ba351c15f80fd1a3923d606486750c5e18e491988f50906121c26f9289807e0182919d2c300b529ae31780c90c760a7c52448b991ea29ac06688b891eb032c06788f4925b200449646ab8e3e005c3d886aaa43f061433681890bea34ec3438d3e9b371cfc38bc7df0e2d34060bd814a939b184c2fa49c783de3512496c62f0c76271c14f866d0ce20c944968d4e938f22a431786370cda19cc33883251492365c0da8571172126be34b8a84925b19bc33880b7030e052c496815f01b235cc02d8103194d22a633688a9139924be36a8096925b353c0c28d2e923f061c68e47938ff61e4a454c697135d229e138829085ef09c417b489d87ba385a443c2211b9d2006338880115e1201e02686712506070c6f28d48900319b455b830f17491ffe138828e8f4b19bc33880b702ca052a3a6c3ff010d1a266a485c11aa9188690f8c8e858b0b1431c818b031e12b4337866d140a248c4fb89f50a4e38240fd8e668a53040c64d42c5858a14a40c3862124ee0aec95a8c9903fa3712310d285030219d4337866d0c7205d431082bb039e063c00d84ad01061a7c45688a9113a229c07785271a7518866928d6501f63402294c529030e19bc49486711242060433a8175110e04b434f92c50c4114a633789290ce224840c08675030e14a401e80410c4205dc09688868a5319bc494867112420b1412b92e3030e016c310812d110e19b429485f48c4306046478d410206062c68e452984ae0b14971818100b64b640648807101224bc33789290ce2248433689350bb20b3c18585fb0a52247c06e8927088e1d3423387990f221ecc3fe87ff25121a2431286208e9b12bc267924f126518863a687a505ea13bc12183c924fd14a613882910e861ce43b087fd0faa20043a682f5048649fc29483c90d1218842e1469f8d3e24b4662814f199124b60aa815119e91a7e67c8d4102a63332162c92d058a060412b86750c5e18e402d803b007a00fc9748187031605dc24380a7138e076434f49c799fa03ec691469fa52e1a7c4438927019a340a4abc61f0be924b60c59297058a060496c892d25de1a7a496cc9b102b27046b3469f848a013433685f90bea15e42fd92331b390b1612b8a1125c6013412480090c6e20540538957138e0b1403580970d9a1a7c3618591255a009c01d803f25464a5c969892d03b233446cd83e500f14b4e97692d319a94ab602d8956858b255c97180090c6e164450886730cde016c00e803b2546186496f82c507ba4b724e3c4250846063c7234957902a28449719285138e255c2118cae92af28449719285102a271c05392ad193601a44ab81e5197d4ab6338822103364bbc0c392ad00ce323a4e3c0a70ce2078c4e382210046061c97592f500ce040c68e52eb8cde107c21283dd031e394a4e3d2eb138e108c97bc1031a654bae03489c0938f078c05389571383040c693495783424ab240ad2e3009a284412480090cda18dc975818125b2324c0f185911aee108c2c088151382271c97a85dd1ace255c93f52f58ce208840cd92aca5e719bc1ec92db07be00a403b52f18fda1c3296ed2dd1b3d4bbe0ec81e3192d4bb611582271b194bae0c0805b25d319d401d803d030e4a8c66681771ac233e46a081530456076444352e7a51a3332972c7ed0d794b8e94280091a4a4b8c0c08d64a5c7040c07d8c99256a340236dc04b012e1b6c07852e18ffa1d3296fc57d0b02392a96ec223044a4a5c6eb52db8cde0f6467183f51c8531de2bd8c76a5b3029c0518c92a5af19b45cc929d0bc62e9296ac14d02614b4e1128cd0a5a337042c08e3e8d8b1fe4362527fa4fe0972967cd47259b16046a94c4b8d02312a512c7f90e3525fe4bf870c858b19b45128a290bba0b12965c1512593025c03b92c78d9a1fdc36152c58076020a961c675258300ec01e8178a57f107c2118e3e8d5f1dcc04b86af0dad1ab638487110d3e1ab435c877110354af636880968d4f025c36686d10d3e1a9c35c876d1037206c02c52bb812e0dec36892b98fda1db2959c7110f62)) (q (ReplayFast.packedGroup 6 0x1c243d887f70daa1cb4364930b04c220042fd85e10bea34fa364c18d0dbe060c69080a1123e34740338d25031e34bc12880490e221ec436a80970e1a1fb43ad871d0d9218dc33687fb1a4e06841798317042a17a49928d3e8ff7247c0c68d1d00ce060c69080a10ce20874980822325b2331a387c06704a219bc33686711bca1c44384870d0f621fdc3f686d50e5a1d6c04b831505e6349c110821d0046088c1ee825b1a6a34a420f841526391b7e31d80ed02064d0c36f830b059a1fec1558a9d100e1c3c54d894894d7108c6bb49498ce237dc9a28a6b15311fee08193430dbe0aac076863b06160b3454e880704a2012405192310ff61c3c4a48e688e1f0aac54e870f100d252603382510ce24a1c6ee82f312914a1e337867104420874011822307ba4a0420f8e528ff7012412882ab153a028c918880700ce247c9a787fb250e1a1c2129322a63f4c8404b52878ce24a1c983928f84460872918c66d0bf217d42bc85fb24620722403c251123e19b455288070e221c2438687b10fee1fb436a86bf0e5a1d6c18c86871abe17d42fd928f1a96028c130528f8cda17d448f80490c26355c6ae80a508320ea404b800100b12a760ee8d610556060c9a58a9b8cda4d1455e852115611fee3378671153a2a6a36fd343251e4c7c48f928f1a9e040c9a180ed0c760b34986934d0dbe1fec714894d8cda17e431b858c8ff7247c6a78067110e03b4024866f04a6109496b930b0ff6071438887b10daa1dc404b894d0132385c66e84ed26022dec2e08dcea5af094c02480a3012e1b3436887f70fda1cb43868261038a17ec2ed857925ad48c69188260a51f040c986934d2686247c0c08d41268e4a3a986c183031e35ca4a6c66f07ba3854193849708420e023fdc57d1c4d1f8e3fd87e30c591b7e44380b3009225340e187110f621b7c98680f0929b19d4337866d0ce619c4122824b04a637a46e78e2904424c042fa802319ba184c1ee8e1b081e385c1f1894ca51f02cc9a18103009219d4337866d0ce619c40c0832505464a3c6bc84ed269e091412582531ad6359c6c393010bea33343098d7d081e0f8c4c3534f809202cc99587110f621b7c07884971aed4a3e337867107ba35dc0118497044203c46b386dd04964a3c941534d9c4606046c14a6b80ce0944024867105e604b46ee8221043a4c040cd822319da070c04c802900ea29ac388534b83d6399a387c2ab04a21c3a9a4c223041d1c3e0c180b3009219bc336853b091603c436e87d90e1e4cac9a3c1eb1b092a966ad81831a812a763368671154a148454e5343820635940c18dc301da06046dd863b059a247c6a3866f0ce24d0c6d7822100460f746e084ed268b19bc3368671155e2e041878ae8a687040c6b281831b8603b40c08dbb123e351c337866d0ce218e41798af715d2149c2568ae6a67f13b45c0533b844649ea99bc2f306294cc69728730910f19c40cd81a1110d4ca61ff843aa5b300a496c530f8af217e296cc15100e9487e2fc8dfa923f05f490f930f26764c3c0be8189030a19bc336867325624ca467c891f083a109420c842124f237542fa8e4b1c8638fc30983d925b634241f7823d1bde10dc7168227074627ba67cc63900d201940358d6719aa375c6ea8d09092e12b46ec854510d1247e958930f02fa4cc4987817d030e0614024866f0ce24b6448f81031ae64cfc67c824d005202dc04b814b0d9a05343fb86c300ea08a46b052d982fa014405092d901324cdc6b55341849a090c6f4533f999a1e9467c5337824e22a40be866d014202946be8ccd1a124cdc6bc533d849a3852994d30f02fa0624994533b8206359299cc2551bc14cde2e089cd1b0d4abe9588d8c83af19bc70b83dd1c2a008c1938497255e075a99ac49716114cc60818d669b5707bc0fe8daaa61f487c09388a902fa06240c38185009234946908d2f1a764ac405093131a4e01a412680970d9a1b443fb87ed0d721db499882a3266a34d42e08d3f261e206a99ac0490cde0f746998023064e0cbc0eb8d310af24cce1c5837aa66306140c48d3b2626061c697921f1a4a4ac4693824d02fa3484050804900d2025c36987d90eba1b443f6876d0d9a1fdc35c930f103634fc3438318a65f15e40e8481b809219b42fc85791a6634f41cb881aa62f151421a53118d0e17b42fd826aa61f061469181f71a79487e0be8189030e06140249311261e34846978d3b01420944989921f262e025c36887ed0e1a3794996c1dd1a453796338928303863794693521f830a061c9878d2f04a205f469080a1262218ec0df82cd024e22a40248d2903c620d490f532b8ce24a0c0e18de51acd4c3e0be8189261e4ca60818d82a64f03f467c5319884a49e2987d319261e4c440c281870c7606fc166866d02064c9c4a8497f92fe0722993c1bf02fa18dc33686871b0e4c962c685f8a61f061c0be930ea63307ac98c5323812e0c64990c6d30fb21d7298cc17d02063612988d31126314c7e0f58e26a633049c454817d030e0614024866d0ce2348469780a104a24c6498581e3243e20e41878858a43f06140c38d2f031234ec989866d0ce2025c94086cd04461fdc94b872d1a4e098410485fb243e2bda98cc185031234ec98981871a5e09440be8d210142049c45480490cde19b43389317012e1b343fb86c32632331c014891f19e6) (ReplayFast.packedGroup 6 0x1af638186bd0e5e08946d552318d9a025a6d5cdab031a369a6f2cd091c2d36ae0818d228e5f000c38192b10a5301446ee818d0a52349a35ec6730006187c38185fb123e4ac41e780491bca08f468486bd1bba377c6ea8dd7031e07f420d8d9124fd1af633980030c3e4ac46f2823d1a121c0c2fd891f079e0124121872f031e1af46a98d5508362502397c003123e4ac41e780491b56391c729841b24fd1af612186730006187c9588de5047a342438185fb123e0f3c024866f0ce2312c179894104be2ba457887310e5e0f243f687f91caa38fc35e871b03fa0e5c107800500b1379600187032562247c33882c51896248c0fe8d5d1036377a625ce23031a22860818d2e90370bcc4f447038326000c958891f0cea19bc339881b0832107421087031baa187c71f8e4b07b2342490d92db086e05dc11e8e2d02a2089c1d188a0903717ec3398619123e000c95883cf009236ac40d8c4b1b234d041238dce9897025c36687f70e5a098240dc639000614740c584ad1b564ac440d82431a4e375424b89629037247c00192b1079e012404b86cd0da21fdc3f686b90eda040c40d4a2d8a8a0ea421a470f879e35240d087108e0710846a946d5814602946b586131af9000e4a680028bc3108470a40038daa062c001805380a6094c12a8dba80a7371c1288e2880071c3c36a817f0316178448f80490ce2014c6e38d5f1b0e38a4734927900ce025c36687f70d721c0c0018de1044208740cd82231b5a0774016871100b206f42cb8e6a8007247c6af8067009249e404b86cf0ff21c6c377866f05e60684107822324fa04bc0998013000613b472b83d907ba39341ef832f259638ec677838b1a124a7c72f40538e1e1b540c585e1123e014c6e18e231ab628b46ee82f31896108c7234c4b945a37740d0891f1ab6019c024866f012e1b3c36887f90fda1c6c3b682150b82394c1ee8e47064e0cbc2c08a9da66638da516c91f1ab6019c024866f0ce20884011819b07ba369c72981dd083e1c442c08e4680a71c3c36a818b009219bc3368425153a014c6258067012e1b443f6876d145a36446dd8dc11b7b1a1c99f4d919bca36f40f181dd1b2137960c5866f0cda19c40cd888704421a1c99f8dd69b7b1094024806703161c442c08e150d0e019c212866f0cda2e0496b8ce389da37c2625c6d50316109448f866d0ce2351c6a78d4b1a921a1c0f1822110b2066c96b4053953a109448f806900a6351c6a581a103c64b5a54ec4250e1e247c024866f153a22a46a38c4b079e1a2404b83dd0da24b3c6a98327065e1fb46a8876d2665312e48f80490ce20884980819b1992351403281dd259a1c4254ec4250e1e1b540bf818b009219c403380970da21b4c3f687d90eda1c343d78053145a2a746b28d731af2359c6b0868709da08840ee8531003e4cac24582a301f12a76212870f0092019c04b86d10fda1db40298a2d0da61f643d786cd0fee1b0c36a818b0ce22a746718687189613b46eb821d2602088c96c8ce499c7019c3388dcf043a4c0411192d919b9312e36a817f0a5a375448f86750cde19b49808177032a241a54ec4250e1e012403380970da21fb43b68053145a1b4c3ec87af0daa062c31b8591153a36ec6e085478d0e13b42a3852c953b10940248067012e1b443f6870d0d9a1fdc36186710b022a6c110821d2602066c11181c503ba4b646684a9b8cde19b46e78dd70d0e13b46244a2d809219bc33883dd00460c9c19782211ba236bc54d8dd480a71094387804900ce025c36987d90eba1b443f6870d0eda1b343fb86c30daa05fc0c5866f153a0f641ee83df064e28b419784271a12312c6de805319c605449794dbd80ce36f4669802f02a201da029c067009216046ce837b00a60e2c9658cde989701246b28d771aea2a6e2c09332945b19bc36a818b02fe10940248067012e1b4c3ec875d153a0f7419386d10fda1db454d8d651afa35dc1c88a2c95371b54337818b084a012403380970da61f643ae8a9d07b20f7c36687f70f122a6c70d8e150a8a0e442184a9d8cde19b454d88071c2d2a6e34382f3062d1b7e33786710dbe35ca3fdc5c1161d1c3e36a817f0316178448f866f0ce202840518099014a35046b98d831b0e35ac6668d7d260234246b386df9af20bcc2e084ed161d1b562f086df123e012468e8d251a76019c36493130daa349c69181dd0ff634fc129870f0e22028c04c93151a511fee36f891f1a3a178469d866f0ce21b54693822100460f7469a84ed1a4a348c0ee93130d92019c024866d0bf217d42bc89490e2209441228d2f1a5206043098d211a6e15144d24711a516071236ac6df0bc234ec9898d250d92247c68e8067009219b412587fb1a7e17e42fa8579265a071438887b10daa025c4a4c0a3014a34a43098d368ff71b7c692824b0bc234ec989891f1a3a19bc33687fb1a6a201e27685c118951fee364891f1a3a019c024866f07b20f7469983df00420074193832f0b0234c4017838b06f61da43b5876d0fee1fe43f687630d421b441a38017012e118c05880a1013233cc6908cc702d6038a2f0c6df031a349499686df031a3494364818f1a5e0944024866d0bc207142bc85f91a7e1c3e2c08d328d9319c40cd81a10442349a2f0c0490dbe06340c78d2f123e347469281831a420284387806704a218ec166866d0e22))) (q (q (ReplayFast.packedGroup 6 0xf3c0248529031a356c71b831919d914a61268313123e000c95883cf0092040c6988cc71a3a0c6601792ca86270c3421184211cd2060c0c6929b1b0d0c36004866d0bea184c1868421082e39640c1818d1afa040c69b430d801219b42fa86130bf617e42bc8003123e4ac41e780490cde201c1868ddf1cba09341c88097138e1b4421987ed07be1db41ec837b065a3952186c807001219b42fa86130bf617e42bc891f00064ac41e780490cde0e5c4e383190a520c341bf837b092e0c9c19683dd1a6a05fc6bc430d879e19bc33686710eda1dbc3f687d90da21b7404b824d1ace35246ec817f0866349c1ef80b3092e0f640788dd706260c342768b128a53012400192b1123e0f3c33685f90af2201c1cb89eb030614a46ee49eb8632012400192b1123e0f3c33685f90af2201c1cb8d670a53093404b86d70ee627aa18cc04900064ac448f83cf0cda17e42bc8807072e0c644f5876d0fda1b4404b824d0a5127ae024866f0cda0dfc1bd848b065a14ec2f043198092000c958891f079e19b42fc8579100e0e5c4e380090bea184c2fd93171bb2093418c81f71b45271e337878d0f1e1fb43af876d0dae0dec04b8327065a09341ee8dd691eb15149104807801219b42fa86130bf215e4001891f25620f3c3388639100e22a46a78d491aba355c95281810316063c1cb8d4d1a8212b468e8d5b03fe151424b831904162c12403c8071c4e06040c588f4900f002433685f50c2617ec2fc8579123e000c95883cf009219bc1cb8807113a271c6b98e1b02fe34bc059849706fe1da43b587f70ff21e24377843307be0f6470b84ed25aa06624e3c003254a06044dcc18b119335bc0848d20913b4c349a64807900e14740c78c4a900f000c4038e23254a045c7044807872e002433685f50c2617ec2fc8579009222740c58103100d22763378e1b0a8a10d43c687ed0eda0dec193832d1139201e0c98003123e064435ed2a50d47045c696400980121a8c6f48181031635ac0818d288d47000c95880091b96247c6a586750cde19b4339867105e61a8c5158dfb0bea187c6fc8def072e108420d8df71be2060c1ec8d091ad610dc0bb8cd702a22322351c0090d4637ba353c5c10d062c9a1e5c24d05e6004c00a813507960852351c91f00064ac41e780091b96093402480970da21fb43b6866f1bf20e5c351837b064e0cb498246a38cda15e42bd921e8bcb0f7418ac023039d090e24b86871611002648f800325620f3c024866f0cda19cc18a80090bf217d42bc85fb0c3e109c12182470d4605fc0c185e5012e1b443f6876d0d4e1af47338d3d19b6125c72a8381064e0f7235ec1fd072e0c62353c91f00064ac41e782470092025c36787f90dde354c7238dd51a66392c17980b303fa04d493f84ed044e4b6c71f45e58ce6187c21380032562247c33786710bca354c7238dd51c9610741798e3f07b24b6c684921b086e089c11e8e2d074627aa2f2c6730c3e000c958891f0cde19c4210841b154a37747338e5305e60e5c1ec8d09086e33b411e85e48d47090c123866d001217d433980030c3e17e42bc8315123e4ac41e7866f0ce235046b38d851aee0bcc0fe83970632106c6bc83d91a1210dc11e8ccd0bcb089c4f5431980921a9a121c009000619b42fc8579062a247c95883cf00924c3418c8d671ae636146bb8d830486062c1cb84211a42025c24b930286330c549868009000619b42fc8579123e4ac41e7804902fe06046978d911c4e38547118397092e1084357837e80130c5448f800325620f3c024866f0cda00246c88319261a35cc6a78e291b9e388c0bf8d2f0166201c0eb431980064ac40048d91062a247c1e780490cda19c44dc8319012e1a8c3688d411ace1fb41798af715e21db42e085e48d47060c18a800300124ac46c889b9123e0f3c02480970d9a1fdc39686a30d0e377435e8da68d47247c00192b1079e00246c88049012e1b4c3ec875d02fe0c5c3518d2705e63472351c91f00064ac41e780091b22012404b86d30fb21d7418b86cd0fee1cb40bf8315137219cc35192af03de08ec12d92d301fa023c68146a3923e000c95883cf05e622a410489c70d4526e648f800325620f3c0248d871bc2060c7349279012e1b343fb872d1b5a1af60f7822504b5179618c80490cde1a1c2f385e1030635e41ee8d77064e0cbc1bd838b1ae91786024866f1ca60f747238327065e2a7218cca6b084a0c622efc22513d90c6621181831c8d075e2f080970da21fb43b681d70546385424b86da8423000c9588dcf123e0f3c024866f005a067c00b8211064e170444e43158d7a000c33685f5001236ac4dc92b11b22247c33986710bca0c546af8de10476206a18ac91f00064ac41e780490cde177c94081ef062a073c9578801004617049844315923e000c95883cf0092177c04b86d30fb21d740fc819305460c6418a85dd051a0bcc6e682bf19e9179648f800325620f3c0248e290bbe4a040f78d968bbf19b42ef85e5174926e633685f504b249f44dc8e28a4fb0964338895304b219b42fa891f00064ac44dc93069b57000c33686bd0bea002495886711b562ea45798ba1041237846e786870a5127060c689c09b57000c958866d0d7a17d40048d91123e01241e7866d0ce225045d48af3174217a49838e288e5f4afc726841b1cad1c0e711818d1a5d) (ReplayFast.packedGroup 6 0x17842944129811e04a41074211811e083e97b8d7682530024047812903af04ac98c8e46825719b42fa86131c8e1064721412980064ac40478dd503163854126891f079e012404b86cd0da61fdc3ec87890eba04a47238e15049a0bcc7268687062d04a604780090cda17d42fd86131c8e35dc7258a2d1c85023e48f800325620f3c024830d0626023c6af8d490a5a093c04b408f811e0c3400192b10cde19c4107812904222c3c0eb818f1b9e38a409583198b82385a0ebc66f041e04a43388211161e19b458981d7061a247c31b81911422179c2c48b0c8423075c0478211031e22849864211841e075c189830d123e000c95883cf0092084418c809684230844107c1d7011e0c3400192b10cde18e40c98181030622746e78e29025634bc25684971c2e17042768c1a825304a40eb808f06260c3448f800325620f3c02485e50bd6025c298866f0cda18e42568191041e28422f5c1d7011e247c00192b1079e1b3c3fc86ef026202cc69786bd1a4117960eb808f06260c3448f800325620f3c0248211012e0c64298c18f0a53373c1278e288633000c958891f0322284412788148423023c108851d031e312c986421183ae000c48f8191254a232408181d70626000c3378d3b09da34d41ee8529065e34c20ebc08f06260c3448f800325620f3c02480ed03161c0c6e78e29049e025c36787f90ef604ac5138e168257247c00192b1079e0c4c024808f061a38a46e7824f012e19bc1ee8529065e3842094c08f061a247c00192b1079e01243378639025a04a4095819302fe06040c1889d1a5e12b46e78e29092e093c60d85c103ad083e1278d271bba125c60d85eb183d04ae095818b00064a9446481030d4504ae0a6808f06260c3448f800325620f3c0248dcf1c5235cc127814f02a2025c6868cdd0d9e49ec3fc8d9704461a8438d8210811f0c4c186891f00064ac41e780490bc2025c36786d10da61fe43f687d90dde1c6c3b687af063214b4095817f0306201c298812f0bca004405880b3041e33cc111808f1a4608a46634531830605fc00192b1123e0124337930705e614c46ec8d271bba375c1c8849707ba0c9c1bc4807829a201a4e0c47d09c5201e48f800325620f3c1898049061a178404b852d033204aa2f2c639095a19b43388de11a4e090c6ee452d86260c34001891f0cde22a41ee8529065e3542095c319123e000c95883cf0626012418685e1012e1b4c3ec87af025637846ec8d671382201c6ee86870a8a14b2095c12b123e000c95883cf0626012418685e1012e1b3c3fc871b0dde0bcc2f2812e93830c6448f800325620f3c1898049061a178404b86cd0fee1e243378dd91ace0e444038ddd09da15146eb84310a8f0f7c1ec412b923e000c95883cf0626012418685e1012e1b3c3fc871b0dde00240a6812b0a8e1a7c4e382f3138204d400880b1041e343c11189eb8086020a4e3cd67029e340a2a3c12b123e000c95883cf0626012418685e1012e1b3c3fc871b0dde151c17981350bcb00444e34547829a0c6448f800325620f3c1898049061a178404b86cd0fee1e246ec8d670722054466a8041010a0f7c0ca84308257053448f800325620f3c1898049061a178404b86cf0ff21c6c0968547025600140168cfd1b1a334499d820e8257000c958891f079e0c342f083130092025c36787f90e3604b42a3814d025606342f289eb264e34824f5c14f020633ca2f2c91f00064ac41e789eb020633346b385e51ac127ae6938cc71a46179693d819f2691151e0a88d671ac2067c114820e82570c34189891f00064ac41e780490bc2025c18c812d0256053436787f90e361a8418586750c5e19bc33986390322151c0a7815114d602d44f585e514564894240835307ba0094207819b24f6005c111832d041e375a535c66d0ce2344c68d8d190a8a1a1c58b45e58632000c33a862f0cde18ec33980b513d60384071829b08fa28ac15f85e5081128ae33783d9010a33942768cec93d7000c958830d0bc20c4c004891f079e01140208cd51382337a2a3c00325620c342f0830b0626002448f83cf0cde361c6b38d8313821b7c6ba832f07b90c6648f800325620f3c1898049061a178404b86d30fb21ebc18c88a913d637846eb85310a8e359a4f5c30d063222a448f800325620f3c18980490bc2025c36787f90e360bcc4f589c7841e088c4e349eb861a000c0cd8718938f098c00449c18092025c36887ed0eda1b3c3fc871b07160ca41bd857903a2066c98d820e920f18e428e84ad0cde19b43388b13161213b424b8d349153000c958891f11521a263448d5e87a317041e84547900e151c6ee480780064ac44e046dd8cde19b434384ed120d14c60bf81831a4e377424b868709da14c22f0c24d26710c66189830d123e000c95883cf009219bc1e183d907ba0fbc68483df063237846e882550a52025a18cc327003a00840118313061a247c00192b1079e01241268097063214a471d8d5119be1a1c17980290bc24b2c0bf8d748bc3147433686710c7212b499a8d308a531b443f6876d064e008c024838b265e0dea18cc91f00064ac41e783130092093404b86d10fda1db418c8183265e178218cc91f00064ac41e783130092093404b86cd0fee1d8c361867502ee0c646ba8ccd005e0e2c1a3807708c6038c34f4319849a0c4c48f80032562)) (q (ReplayFast.packedGroup 6 0xcc00b86a10ff21b3c3b5809719b6026c44e43c59b76253418c8e150b02000c65386370b2219d433889b9163e13b40968e23122a060c95a8174862f36ec4a683191c2a160431b85910cea19bc076817f0e0635cc27689b90b82373c36f930102a205dc4814211929a18dc2c8863b0422370472b92d11392253472b92d10c6e164433a866f0cda05fc0c68e530d0e0c5c62482f3025a375c48b930102ed08464a680530c6e1644397929300ce19d431d867112ae0b342f281831536151c1039301043a08840bb822303360f142f58dbf1a4a35944038d89065a02cc0a880330136005c10880748bd70aac6998d211a46331c2c0809b1a7a077c38843c58bd60f1496f85eb8cde19c454f8acf025a230a2a3c6370b2219c434485471b7e36bc6e282f30b8217aa54dc6370b2219d433786711b8e34fc72682ab1cd615fc54f8acf260e04b49808177118517964a686710bc927261668d3505562ad22a3c2ab0a8e0bcc69346898ce21a2435ec2f30d79255e4a68671031a17964ab85e513922a6c6ee49c98ff608824abc6370b22000c337866d19323304657862112ae32ea108c2110d8d1fee00d805a80f34b1c03c45478ce20aac6998d3f139a151a344cde10c6e19b46ea859113921a0c56f45e585e619b433886890b822c9c34385e48d1318dc2c88e4d1cd213b43fd428d8d120a323fdc66f0ce20bcc4a487fb16192be672780a91af12a8670d80a91ae52a760018c93015232d254dcde10c6e37542c889c9153529ae9468cd4945b0e3c98b4a2b88363852513c605086527364e68d3e942337c46e585c11bf527469a08d911b9527362e08d26939337842c08dae938f4a8435c49b99b760c6433786370b2238542c08c4492ff08746e747c18fc61f024abc6870b0231224a4c66f0cda19c4179868716250f4619683d0861b19bc3368671061a2c4a48fc639095a19bc6b38d270a8a125c60b43118a8a0c42483cd73049a359a188c66f0cda19c45858c3f1876082c1888dce919325fc04b48a984964a0a450c66d13991b760a886dc90371dac3fc877a902b012404b86cd0fee1ae402c80050e21201e6d7930119a51fee6e3857f1cd51b7e66e93011b9d1b5e336867312ad1b564e189c90bce274235ec5c115411a8e03386a28d571aac0478dd48d57106c0478dd68d4f091c1288db28d4702cc15586da8bd715ec58f45e59b8639a431b86711c8e16442a3c581163d0f166df857b1b890c665088e28862f395c31b866d0ce216449688b228013002404b43138f1210ca162cce5047a090e113881a842b089416241298ce2088401180918cde0f72047c6370cda4ac499240098da24b9402c40038cda247c00480a3013202940018d4b1992355c68489cd1151000e00480a50132028c3378671011e06040c1809125b604a40eb8003042a388c7298e6905e61fea10ac0030252002404c80a501224b6c04781810cde19b43388215161e2c4c121868706310c3658185231615090e00480a3014a02440eb8e4c842b023c0c080910a8e000e00180910619075e33685f51bde184c72141298122002404c80a525b638fc048808f030613b47234091811e060c0c0817f0012029404c8003256219bc33686710c7212b40eb8091042a0c4c1798b0f16062c4c18b85c10d0e04a41218d3a862f39a424b8d3e862718e4256866f1c4634bc7148e1b19ba125c68483191835085631c84ad0cde19b46e78d271bba378424b8687183d02460eb8639011e060c0bf84ad03020024052809900064ac410a8313062e0bcc12180910251090e1e2824319da342472c42438cda19c412143c599de342472f41299cae394c34389068123000c9588009013202940478183042a060418b82f302fe0c4c05981d70122247c1e7832d09da39a42e081291b4d0c5e7118e1b19ba13b46f243138a5a331c6848d36842b377466a8dd909da34246eb41d78c72023c0c1817f095a060400480a50146000c958866f0cda19c42fa894903ae085418b861325fe0c4c6fb43178cde19c470d8e5905e60c4e24b8b02842b000c95880090146029433685f503ae023c0c1818101320c4c70d82f304290c4e3098cd71bee34246714215811e05fc004866d0bea252431c8183095a029404c80510cde19c472c8ce91cba13b424b83971c9e2be41ec83f70775075e6e586131bb1023e00480a10006023c95289b8811f00240508099199a02946be8d091af2000c9588d67011e361c2e0866f0ce235cc0eb82f306562c3c6ba83c507fe2bf20ebc0090142026466680a51afa34246bc80032562359c0478d870b82024448f83cf1ae61b7c1798d83031a348405992fd02530124016819f0d560852047c009014219b436a85f48013247c0478d53011e002448f800325620f3c0248317025205fc0c081830626075c04b86cf0ff21bbc2f0cd331baa385405982f30269151e1798e148a531b5c04b4317811e002448f800325620f3c02481290302060c70a831303ae025c36987d90eba0c5c294453185e619b433886a68a5b34ec2768d348a534ac46ea82f30cde393472384ed0d0e38fc18d83dd05460c5218bc91f00064ac41e7808f0252060418980490012060c0eb80970d9a1fdc3c4866f0cda17d42fd86131c96391c72183a909da10cc2a38e3e86274cf4186d2b11ba908463f686a4825304a40c68210841f) (q (ReplayFast.packedGroup 6 0x4ac410792b11bbe378420f86371baa1624027832d0af6074404b801b0e050c46338872f012e013c41f85c11c990846339861704210a36958854683af000c33688a10bea17e42fd857903ae329c70b8d731456386c5508e151c4e013c196838f06f61da43fb8789086a10cc2a583e11c3e0f2470841d780a619b402e85f90af2228495883cf0cde075c6eb8e4f15f238fc72a824d009e105c1c780970da21fb43b692b706fd075e029866d00ba17e42bc85f50bf6228495883cf04260c5c1318223051a09341e5831103ae35f46bb8d85065a0e3c1bd876b1ac21fe40cf871b25f1075e126822311420c5c33685f90af2095c05483c503ae368c01d832d033e017c97c83830e421dcc1bd43cb8096013c0c68d3286230c5c188428d862e4ac46b3828d1bb10f2601f9228878b02a404d8ce8862f106c20a8e428623093404b86d30fb21d7499b82a3061b1fec0e7428d9bbe3754054838f009e0cb41bd87690fee1e2421983e314d5084e0018c9b153a32d46578cbf049a1054027832d071e4aea02ec05325620f3c001866f00ba329c70b8dcf1ae6388c20e84ed04260c6410785c110da38541e8877b0ff21b3c04b809b251a3372109ce23083a000c6538d732562228470d8aa11c2a0c44027832d012e1b3c3fc877b079a0f847088135807e016a02ec053256201747298dd705e604d472b868700a64ac46eb8d79000632c433a866d0ce64a346728177047e367c0a88229115904d60018cb11ca635e433888a11c9e151402d803d00764b0c34f88ce80bb014c02e83170c6e1624095c7fb03a1017602992b1079e19bc33888a100ba0f1409585df04c609ac11185fb04260c3409a80a91ace0a346c1430d8cde19c472c8dd9051b13b41464135812e1b443f6876d0d9e1fe438d86ef0d9a1fdc3c4862f0cd219c409a8ddd1cce391c17983cb071e2bd41bd85a312a504d627681351ace37545168dde842709ac2fd826304464ac42ef83c50792025c36686cf0fee1fe43c486ef0e36084c72c8dd909da04d617992f9002204d2109d2b1061a37747338e4705e64be41c78213002210cc1e38134861b4ac431c84ed268a0afc25685e1061a0bcc48f45df849a241c6ee8dd909da0c42095c41b02550f261e48d7d01364a3467443c98152027c97343c58ce2013c6ea8e471c8635dc179854510750846958867304ce023e946823e80bb000c64d82f30421014e02e80531a8e352c0018c8f0ce60f146a28d4904760764112892280bb014c02e8e17011e060c6dd8e2309da37a40018ca71b2e07641e28de91b2e19bc3398dcf04760894494408f80ba014c70b808f063237a431b86730c32162c71385ff2539023e6f48d73014e36ec122804d0006329c3368671011e1b5c2ef83c91b2e067422085fb0bf215e40e287090fee1cb412e8223044a25fa2efc66f0cda18e42a0c3b70a76063425443c983b2365a047cd7300ce388c20e808f1bd2029c0268245012e1b443f6870d1b9e389c0f28d9d0afe385202ec05d0306253402980030bca32c472b8e530d0e0f241e2c671078a016a1e4cd9f1be219b433986711bae08ec17985de878b006c01d92ad043d01764a680530d4e019c31d866d0ce20f146e08df11cae35e402680a700ba394c0c682cd1a6a20041558a99157a0bcc2f485dd1bae4a3c4a043c580a6253431d8671078a06341668541043a0f246b28d871a420aac34443c9844618ec16693450d4e019c35e80a710020f2437f870f1a4a012c30189408e1f2004336804d12824a042ee81d9157a0aac69146ff9b8e36b402686df83b24a0235ec63b059a36cc6fd930b0d1319b436f45418c760b3435386710a821a246b28d671b0e348415586bc8d134d14033866d014e20041e489cd0096025c36987d90eba1a242e0870f1b5d1a266e38de105564cda2a0c67114224bfc57843c58d120f1202ec003196235e472b80670cde19b433893190d0e025c5c08af70d9a04b43fb88e70dfe4b0c0cb85450a82393c02e8e508e1f0aac36fc68315791a26029894d0dbe4a34001866f0cda3304310868919751c0e36887ed0eda017c1c1837a8dbf19cc338824104391b76337866d1b791a263438b808bd71a5c4734547800619c46608c9b0b820bcc57842438ce608f40018c9b0486327a162cdd71be219cc33882c48487000c3388243190d12463698096878b014c1e2928d0cea19cc338823d02ee124417985470bd613b41218cec8bd719bc3388ae88a8f19bc3388d6b19ae37dc0a884ed119912463378cd51ace37740a884ed11b10f16001866f0ce2326c310828d85e62ba2029c0030c7619b4338863900a6353c6aa8c8f1a8e01ac0268251078a0a346af9301043a088420f8d451992088c00d80330a8e01e404f809b1aae2a946a0851d0d0e05fc02e82cd1a3a356425382ab09222b322a3c003191e0f941f18d51243a355a1e2cd4704a201346aa806b0cda19c445085f91aba355c2bc84150a8e4c041108d451992066c0ef83c48a8f35544508d57082a19b42fc85791aba351c0018c8f0a8e027c9468cc88a8f0944026870f03be35121e2c09f0e210c5e00186751982188465d8c931292326c98081770dba321a108c0030cde19c43108cbb196a324c2a28b0a80a7019c949894d0e5e014c1088e171b760c6470a8887065a160418b8d2f01660f142e086df1b2e) (ReplayFast.packedGroup 6 0x1d7c3b3468d8f621f6a345c7b10f8d1a263ec87ae8d071f6438045e18ff21782334c7f90ec9199e3fc87048c5b1fac316462f8fd218b22f4c7e70c5917963f0862c802f1a9400b45e18d42005a2efc04d1151170628b92648aef19b434645718c8e15c214fc64b053d15d63368690860719c418145738cda1a2a2b7c66d0d1d120e32484828a0f19bc28345098cde1422285c66f0a15141633785048a97191c2bb45478c8e15ca2a0c6470ae912263248488890b192424244818c921202243c649090d0a76325829c8543192c150429b8c960a6a184c67106110c163388304860319c4180450d8cde143202ec3c300b914c6325922c8a5b000c65a4525800632c21e8c003195d0f3e0018caa8797000c65143c58006327a1c0c00319350c660018c98862f000c64b431180063232162c003191d0a360018ca68497000c65f42438fbe1c9a108c5d10cf9083e26e866683af091c053825a8343149c292931f0635023e128804d266e023c941409b84a20bcc941831b011f1c343f6875a80bb014c0c380530cda19c419280530c7601740c582ca80bb0a8c029818100d6063c0d0809b011e0172098c43708110176151805d00a6063c001866f0c422dea02ec1a100a6063c0c0806b00ba026e98092970422088c00d805b0006323c6498621192e321c059803302a2026c03a81310d861fdc376405d80a6060404780031932326c12585c100ba33020d0c053031e060494281a10cde349468e8d210d9234ec296841d041e075c5bd420f80a64a140c78d1d0a5a060469086750cde4c040bb8cc702a223620ebc06b0cda349c4e6824b114217e469b857901524a2c0e5409780ca0274115803300e9014e029817d00a6000c107809704864ac402981d7030a000c6468c93051a03ec645428d8006326c64f866d0ce61e94643823d044e062450286851975090e0298003041e014c0c2863b059a025c0eb81850006326464f8c8d05564bbc4a5409780a605f40298003041e014c0eb8096842700841b94097812e4ac402980030cda32c464d8213198217040c48cbb0d0e2e92109c06b256219b4450930f0425025e029817d012d08463388220812f014c04b8003041f075c653409780a6061431d82cd012e075e33a866f0ce2016c9468019007a34020d0c04b009a349204bc127125a0614001866f0cda32646588c93191a0134128806b05560174660841f0b82326c94b93010446325c643809b006601e41e3818915a61a1c65d405d80d601340018671114232d454e8415012e1b443f6870d00ba072c0cd81a10442326a02ec003197e15fc657405380a601746aa8d53009e106c0eb8d4b1a9e000c64792b11a9209341e7805b1a8a009c01d803f044a33246a8809d07ca01e20ebc05d00a6000c1218c8e80bb017402981d71bd2000c65392b11b9e385c33a867300b6365c11d803d00764b0c01f82251a1a33741078e1083af000c1218ca6811f19cc047405d80ba075c02d92c30331075e0eb82f300ba19bc3388ae90006489a0ebc1d700a64ac40018c9b1bae372c33a867300b608ec01e803b258600fc6818cd525a63744107c41102a60f9445141d780a64ac433981d7041e0844047c08f04c508460018cb10a623302107c0532562000c64d928d0422014a0ebc0530006075c1218cb083af014c0eb820f04874a34108d2b10ce64a8a107c8a1062e000c657832d000632bc4508cb5197e0e3c027824d25620f3c33682630446325c0cf92f90e3a1fb43b6930f06f5075e45080532562000c33a8673193637640eb803d00764b0c93a803f1a0636342078cd51ba20f8c0a98ddf0ac623b20ebc0032562016c64d405d80a64ac41e7805d03ae385c6e7820f0632170418c8de90c6e19cc30c8e270b1238542ff8c76841f37a46b980a70006329c95889d10cda28ac70a804f065a025c36887ed0eda1b5c2fc85791c4e0dec1c492731c21075e02e80532562000c0eb8cb1251a0b120ebc05300ba075c107824304224ac44e88de125621b746ee866f0cda18e46ea828d00760f2a146c41f079e372c6b380a7009e025c36887ed0eda0cb436e8ddd0cea19bc336817719aa054447088e70a76179c24583808487014c02e81d72562083c10886730c3619b46e58de11bb218143418ba8841f014c02e81d7256227441e7866d0bea17ec107821185e6016c33a866f0ce619c401e803b258600fc34f8411119a23441e388ca841f372c6b386ab1baa377c053804f012e1b343fb872d04c207c46c641d7a562000c337866d0ce2326c12182f30a8e2bc457486d70bea32bc1e38ae3197e10dc1ff8ae1071232aa02ec0532562000c31786370ce6075c02e8ca71c2e373c18c85c1041e38542c48e2703a215ec00d921d1b2e15c4708856318c9083e02e805303ae000c1088ca680bb075c02992b1000618bc31b86730ce201746588dd71cae0bcc1078e3f0b1239540e8857b003648746cf85711c5e158c58c420f80ba000c658805303ae084202ec1d700ba014c33786370cda18e4146820f06220f142c481d100360f2e2a0805e878b14c494a8d8686234ac431786370ce618e46f08d670152026c6ec8cd50076375490e805f031a0edc6938ddf0b1215bc3338ddb095215ec249899f185616bc618420f80a64ac41e781d7051a083c1e282f306221b3c3fc871b0e32066c98d92f8878b))))) (q (q (q (ReplayFast.packedGroup 6 0x17d42c7410d9d1e043475a40f183964a640784d479d3e03ec7444d4588f619f26a0cd4122da45942bd916e9a8335048fc857d23f535062bf8581241134fe0ec8efe9a7b144c0a081749a77040c0878fd29a6f07947654d359d7e43941cb90ee9a6742ec76181eb21e534c6289867c9a5f033c45387410da62c7a696cb0b114d34a687e81eb1da9349602b8eb49a47078c0ee910e9a43174c468829a9a3b174c2a54d1b83ba3cba68cc5550b19343e06789488d5b1ab40e24d0d84fe0c0a684c2530389340e07380e10a2e12023b0c7610f19340601d805e99fb49bc0e74cf9816603c267ac3370c8533ce022836f06e611f41df4cef8c8633b619b83d699d31b242e14ce38d921ea2534c6a50e7123ce34d8699171122de45b80cb019e23ca45bc8b7019a29a266fc273025a49320acc4f124b6056266ec5ef0ae5336e227864299af00f40304b0f868618962a885648c47188c3128b0e99a7115c2564cd1868216b42b24ccd8cf605dc0ba8041010d332636887bc919b1cf438388cd0521245e2a889170b85331e13e80d7053d33062ed85530b8508f62ea8081047932fe1a883610049084e00c82129977010c0454cb59dc232c68a4838b229532be16c81c122a923b62a8856711da1efa655c5d3047d1ec63d88058994f1e443ce849a9947033458f4c9f8616496264dc0c908cd326626e9222992f325c7b383e11ec1325e1f183e520c90aa68ce90630552456a649c32d0d51323e3178c8d8da61192645c6d30c5d321e2e5867c98ef14642074c4b9fd63f640a88f4498931a9c39f4c3f84de0a42346c5ed0d1a24ba61dc5510acd30ae2d58566983f154410485c4983713249304b2789b6493a591cfc91e6e05447e542b18cba0ac258fc445096e119a58cc55104120f1c2e44b13888e13240678b0f88ce2c361488b0b8df61e6a584c6c90ea12bf60d9894c95f32bf457c8fed02a63df257ecafd21012c0e0aa814f1eed2bf67ed81551edd2be60a781511e8d1abe357837895bf068c0e84995874607dc2b1897a930b010c0434977932a26141a0897695a706a40d58642959f190c0d58306959b16041bf4aa587ae0f7428880ea954307f40f09154953f094495e41bb83ba06740dd4a9d80822a7229ec53d0a5d2a76119808683f300844e4921101c507860f08eff03ce45120f0c1fb03c207e47784a9b8b5a169c5e94a998b3616842ca8bcc945b28b4535cbab0d2a2e9a516c6990d262ea2515c457107528462a8856a93a31e543e742b59ea2042c79b42ad855a189415a49cd89da0f32057c0af01663ce24e4c55b0c8526e6211857b06f509863028260933f0b94911497f82d60a7a4abc519010205ea4a6c54f0acd252622284b108cd03ae22b850681cb03ac00c80e492830d64244492d88a21d2a48fc4510901245e2b289158e0e1f3a483c5cb0c3d0dd62ac857086d70dac00e8374920709bc476c6fb051d234631f8540919f143c2288482919b18a42b248cb8f261edc2b2862708c92326228848691870d8c24348a9889e1212451c63d0ae122762278482910f1a94391486d86c6150241fc5131077050428348078ab200923c5c3490cd21e2a400c0db090d1ff62ac855700491fee22885048ff3037414f47f781a2056a3f8c6ef04611fb635587a88fd709c417c47e780d601943f347e980d601a43f247e7885a0faa3f2c5510b911f8622384f48fbf01343b892b925224af400681c48f831f042c147dd8086021218dc2f306351f6e052809901463e8a3ecc37b138e0162387c04b092e1c3c91780f08fa300bc05181fd074601623e5c03b01091f262ea84108f8f0edc03147c58c2611023e1c7c3083210848f247c3a3fe105c8f447bb8c2609aa3dcc5170cf91ece0b581988efb01a4126877c8f6328540e247af8e1a1dee3d384ee838f1dec0e347aba5f601da3d1c01900b51e863c28268825f0bcc097479981c603ac05c829a8f1f1364227874a8f130ca41bc47858b9a19f23c1c33106e11dee959837e8ef309c417a477787ce01da3b6c1710802021234fc02306dd001e38085290d721dcc02c800706f116fe322867c8697071438587130cd21dcc34f834b06fa12d42df4769892e03c2189c70106251d9e28a867c8ecb016450a85de8ec34b9402c475f8bca1ce23aec57f06520dea3adc4370c3d1ad635a862c82df05bc33e433186660cc4321475583921d0e959837a8e5f1094988407980ca01e2388c04d0e211cae02688c88d5b013c356409b809a026a393c06925f11c8620c93168e37147467c4719848e0982351c2510d451c3e20e8cda8c43000c31043a5874e0e9202cc04900b104be033812e838701340e1437d809e0df21bdc04f06f501d6032807486f3013c1bc437f809e0dfa099c0670265071e02681c6839701340e541c5809a07120e4c04d039103c602580f0879b01ac1e6407780ca01da107c645041d1c363f887e48e131fc43d046e78fe21b9a383c7f10f71005e3f680168e0b1fb43e247038fda1c1a380c7f724611bfe3fb87788dfb1d843aa46fb8ec21d0a377c7610e551bb63b086fc8dd71d8437546dd8f661eaa36bc7b30f451b4e3d987988da31ecc3c246cf8f661dda366c7b30df51b263ef87d08d7b1f7c3e146ab8fbe1e0a353c7df0f7517963fe85e48d4b1ff43e546a18ebe1f7234fc75f0f911a463af878e8d1f) (ReplayFast.packedGroup 6 0x348a40bc3971ad520466c38d729017192466d41bb805a06ea402c42315991fc62ca8a9a8eef027c3bb475b8b9a1d6a393c24d0e4d1c8605487208e3703b438d4719814e1c62301c50f0c051db60d28df68ea314646ab47298a2628aa391c06700d6355403481291a911b763378671029600841ee818700a51a1613c83008c0301043b6459190e620f443a872516121fa217fc6011016019c035806500d2164439188170dba3ef47cc8f750e521fc441388110ea21c9442082ff1f621a142b788848fe3019403587f10ba621f47c687e90fa61b441f685631f7d1ca640b86dd00ca01ac4058f8d0b96173c39446dd901618042c887f107be19ec36e8821104e204437c87510e4a21044198805104620241ec483380ce01940ad80d10192219c418c3d907ae1144415c32f090d208e1ec83d700460cd441d821e9043208440b806500d2202c30086dd0b961ca47c448219016180436e87f107be183240bc80b0c02205c39188230fe20f7c043804100760224033806b00d220848498ef72016058408790c090471fc4035806500d2174c2e7823510fa442c3f487d30da20fb42b19184902f202c30087f107be1b74407c087003a0f5a404c67b0fcf05042838641060d1ca640481b50362208a36ec7230fe2173c43b806b00ca173c2e9887d0fd21f4c36883eb0a861b72391c7f10cf601ac032806910fe203c2e5887b037208c4391872924a21b441f6833b068a0d04432885b10ea205c240844f08a21f9a40bc4df0d362202392c06700d21faa306c21b00460f5a2c8c60110161fc433d806700d60194034851d0b2221fc40785cb10f606e411887250e461ca439e92510da213cc1f6886f06760d141a0886510b61144240848709be032430688808b23202c30088170b221fc428e86dd07be0194034806b1f32019c8498089010e05840b2803b2182402c412c10f1ded164640587f10c02147436e8dcb102e2154412882b00ca01ac6e58dad0c223efc7e0821b0afa06ac2c8482b80ca01ac7c68dad0b963e840ec8808904b1fc4410c3df103f021c409c01b0435202640981b91011205e40586010fe2147436e83df00ce019403483d707b2008c00e85010436021c7b545918b222142408c06500d2090c11881b1102d1b7633d806700d601942e985cf10fa1fa43e986d10dba0fb4279833b068a0d04438886710ba114424084df10ee1a6c441480f90fe173c41247e780d621ac906886e8c03202c300869d10e91bbe0dc82308c1b0b8414b460382823742300c06b00d218042e38cc10b921764428854d0b1118063f887d30da21f9c30086030fa61b443f387cf0e0e21cc2a8882b1021180e2e988208c0301ac03280690c02171c3ea87d30dde1b44306822e8c03019403486010c0608ba300c06b00ca1ca4368860107d51fc63f885d110891fc63f8885f0b9a21f434e88728fe30194034880f1062207c2e6887f104e1fa40dc87f10fa9207e418806500d2207c0dc88610462221c3f448318b9e1754431480f906620c42ea88610fd215443e787071056203a419c06900ca06e411887230d4a1fa44294831904a1fa42a887cf0e0e20ac404482f84fe0b1a416c0cf163d20ae0da8c2a9017202c416460d8c1a0faa405c80b0d3a20ca40cc4d90901202e41885cb105e1fa43e986d100d601942e6882b07da173c40c80690faa1bbc40585630461202e2e788190b9620bc41887e90f9e1c1c2a885670366202a57ec59915f937e62cc81b3040225343db87149bef0adc0e94df18c7e1632356c27906050df6194837c800b00143564def88ae14cc2524de98a6603aa6f2c3451421375e2d48dd68b6716a42ce85b318d137861c88d7897af2f445eb85db17b92f462f185dd17a1377e2aa85889adf35bc91a43a59ade3cbc1d28f309bb73b1475180fb1d1537666eb8bcf0b6a25ea6ebc5b70b6626f260ac345068625d25fdcc15068a2fea6eac5930b52169c5ea4a99979e2a645e541c3833a09440e14dd188a2141a6e7c643066237362ae80249b97068c10d4dc780720e6c2b183489b8b098c2e7826a8e17091c055860b2441199e333870a9b8712dc25e84c31819370620b83e7006a01e2684c5811a1136fe3248dbd8c8a13a26ddc515090d36ce31984ac9b5f111c2324dad80ca01ac7c94dab8716477a6d3c4610c8535e66bc839d074647ca6d1c63d090d367e28a844f090d35ae1c78d6a9af335e48e84d9d833a070a6cbc79b0df60a5a6bec641095935be6be8d6e873f0e4c1cf8f109b2306040294d8d872246e26c4c3a7235135ce6b991d3075647526b9c3a11ae5361e1c58397072a47826c2c1b9052e360e624856c9afb0e541cb8391240535d679183871e3114966ba8f1e842b08541c0405d80ba14926bcc3a923a935de32385d1242d35d678a83891e6135ce1d191f69adf35bc1d383a923ed35be8f783ab23e535ae1c48f129acf15542b84d658c7a12a269fcd3f1de1358632592169abf145444e4d5d9aba42140a98f809abb05540a78f729ab740d407e8ff09ab3101433e48c38a2a230a6abc5d50102104a1e6c32d0799329e6538e7b1cda054473c4ca7994e39c40a98ea4994f05540a78e6e8fb317341eb44698cba11146538468800b005400287d89aa7172c2a04d5187220e3c7994d4f8ba619f23afc75f051d35360ec81dd1df90976998825c9a97)) (q (ReplayFast.packedGroup 6 0xb444954935944628744f38345126a0a4439f87410d561b4c6fb493585a224d248dc2fb10e20f0c48582fb0ce216fc501478781a20fb43c087870f2a1bb423587f70886049c283491394161a5c504490b8d361a4c4858b5100e631543e9c1b9068a1f4a485c693140921f62638c20903f154c2f385c2902721f4409881f1c5d2426319867c91e3246c34b890a91d723c434b88ea917f244c34b8908916b22fc34b88b497e72fcc34b8bfc95872b0c34b8abf1c6e2822561ca0b158638de0dc826f05292fe65f7869717f138be0a080e702f138b622184668c1b0bec3064e298046086a43ec01f04350bee018887d05f60f5c00e8e27810a08fa711c8e51c3f1a6c46d4e1b98920a5243bc0d10d362ac45c288770aa61cfc3648e198b86385e2ec85729c2b06d44b84a69852a18ac23548cd8bb2109c30b485f8da611b23e9cde519920fb217dc0310fa6318417d8a2a8fa700c443e88cd05f636b443d8207078621c454287e50f9e1f4c3ca86d114d2236c1e18207150a1f943e787950e7a034492786e9095e217a6c3c2d112cd29a634b88e716a203441a28df6919b382446680311b0e21f41e182070d0234146b98a6911ca03445ce8abb0aa617243e7873d187e3846168897094d31a6c5c288db1562154c068887714d21722466c207006221f41e1868119ba35cc4668e09974637ee34d8b86919b34144668b4f1bf603444724dfb97162e543f283450f9e1f4c3ca86d11bef11b46f0c54907d1233634d8d051706236c5588b85168a1f941a280d105aa165446687ce9b5b33b42b84d878aaa15046bdc32f07ad33be0da894c85f719c4322856f0b7e0bec27d8cee9ae70c7c2b74d1f868a48e243ec5130b8f050443e43f98bf2185a018c03107f200c42e383211a3d171e18086351ade0fe61fc823e8b232e049068b72806335cc0d580311ae620a42e3859110ff1a5c42c45c78b8e21bc43f4d738b8e051c43f4a3394661f826b8cfc51f4e182c7e34d6f8ce219f26b5c66d0c85358e2dc85a1136d355e29384ee90570094070882a9aab065446e4c198a463062400c51506ca20026a4c7cf0e0e1892691c0b701c100c601885c78b8e330454d85191a3f19c433e8d178c8a1a0254fd25505f1171e66085c714562a7c630c86516ad219e43386950d26317a433c86718c21a646314d0b91e62e9c34e8b8a8b8f081c6858a9b10f6171c340c6811a231a6c3498b8c8d032eac34b8b8a8b8f19c41e185bf07e21a0445784451a222e3446d8b750b8e03442338d15895e493a688c69711ce2e040688bd88d03039434084af033234445c68b75019e111c2e384668d03345425545c78f2e1e4436492510b8e1a042774d15a44603dc1734d118d2e239c06781951fee150c7fa4d0b90e22a7c682ca4d19ff1a6c5214cfb804200740734cf78c7a1622675c33707b9339e36987bc99b70f74665c337065e15020d5c221035615c2660c22100460f72657c7ef18571cec3c98291181f18ac2334bd9a41a494c4a449d193a2119a5e9c4dd09492f462ee85e717a52a7e32283dd066a0cdc54f4b17a456190a1d2cd6f07492c2622387e124a61192566c45b01ea12b2550c05b07752a7e338864305f615ba54dc3210add28ce92d87f6806300c409d851114652a165cb8697170529ae57b869715d528d63f592630ffd28ce90c85069457186c5ab48fb8e1a1f3c2e448b1916223e634b8695171122c65d4869d171922be5b988878d2e2d9a438c871148522164318a42806300c443f488397a22f6243dc87b170d22065c3869d174121fe288887d8a0e18cc337867c90f71a5c5d2487785aa30fa43ac3670a8121ce0da90028a071c343e740318062144433781470dbe061c1e1850310de081c09381851c1a21cc5c3887518aa1a4c62948758aa217243ea86fd0fd62c5c3498b1490df061c2b745038cde140c4374873946a2a0c54285510b921f5437e82f904da09cc1668a3290c3365c2364031830e00c443048658d362d82430c56f0c371a5c5b14031828e2184018851110ca186a438c697149d186e430861b030e0614281866f10de21c4439866f0cfa334c27080cf1a2921ce25784a700f121c6437856f10b521be322886b95a60882432c43710c9219e34d8a6a90cb061c2b7869d0d2e2ea2431c69d1495218600d82208dbf191c33e461b816e03a203cc4c5098e12c45dd40318c3614440a3866f07be061c0c282230cfa19142b7886310ca088400f81a301d205f436f8861006201e40aa88fb0d2623e2432c221003e03a40be80cf10c1218e0c3867d0ade088c31a8187030a088400f81a301d20b340be88610dbe00c403c8155117e22c4457830f1c32151471040799af636046b88d1f1ac6027c20c804b04a201e2430cd171a22151467b46df99ce33ac2a28cca8c37144411983f500fe186c0c3866f044619f4322856f028e218436f8c0d0d26303a36fc645030e15bc43181870442007c0d1817d01d233fc67b8cfb1a2e34446858d05009a094405484190dbd218e068890d0d26243a430ca870d262a2230dc233030e15bc30f85f50c35217e23382cf0c560a4230dc6970d3a186c2ba8ba890bb131c2588a7690b729343498a4e90a3014455048418b4632ba130c0ab04c120f60268a9e8a7b106429e483b8762270218dc24d063520ce31f8302904f109c6f0482183ce) (ReplayFast.packedGroup 6 0x38dc7238e5c9cbf390c1814e5d9c86009409e8bac9cb304e44094e43850a0a1c0124d879c86361c29b86029b0f39347218e4f1b0e19c428b8c871cba120424380d51aae395c26d926d01f23962708ce11157539767218e4f1b0e19c428b8c8708aa113c6ab80f91cae49b472cc4390d3a2df455c8b3916de2d34077851f085241ca72bc6710a2e321c6854e5587ba1042727ce4f1ae5361e6c38e538c0605046d64d879b0e39360c48dac9b0f19c428b8e43190e191c72a8481090e393406480d51aae2ac46c388811a162ac42b784db24da09bc18580f908720a4439c87451cae0f647294e578562309272ac6710a2e390c643845308aa113c6b988811a16355c93683db01f210e45588b891ca72dd45a28b3116ce0f1c21580ef20dd39461739222958f193c3288ac69c9f06244094e4d8ce209fc18f83011c9749043214c878c8e321a723c6470ce20a142ac86429c87145c32386710cfa172c4584e3f8a462d9271dc5cb0b7d38de238924e9c5f06c41474df7889e136c24042d585aa2ac26d6c18f248d355e32385d1123533d62248d5699d304e4181481384fe0c7c18147e784fe0c7c18043eb8a261f9c40985d107d533263388025050a373a646c7a70e1248fa5fec44f17f92b0e38487a682af06540ab4a938b9e35ba415c671158500c60188a9310560f6260cc521183120ae32485cd0a2a246c1ee80230042007419a882a981f03bc7ac4a09837228225fec4db09492fe62a98c6897e7008400e80e097c715743214bd38a4e14846134baf80ae04925d6c21b060d2c3613f8abc925306e44944ac384fe202a55fc52718412a56022836e952700c42878451028e141a36fc6df14212a2e2e58cca806300c454d8a2a8ebf09bc3af4a7594be1892534c343161e297e64687bc94ab111460e4a2f8b96336a50ec60d051d27d60dc81b5124500c654d803085f71a6c5c1403185f600c42e683d893bb0d141a18bae8f0f033c23340318d021914018878711d6246e3389216919b2f8c34b8bc68caf0d14465403190f60bec66d8787006221c406883c30cae1a5c542868113f206e446646578f0e00c4688887105f6246c1f88656923705341ee8021003a03a40688a85140a06e48008fff0a862e32018c2fb00620f623c3c3d905f70bec33b867b0b9a246c3c38a2a935f125c7a948098cf6208c40449358d3627e23c3c78705f619ec33b85cd123719c42b783d719da0cd428382fd0c8523c610387e48f0f0bec2e685cf0786246c49a88f10b9a19ec4d789dd13ea1e1c5f949f58b9631c434b8c5093bb173c4ff493590e224d44ee89f503720d146f287bd0f7e1b4c37d80cf14d1282e586846c93eb0bec2e58a8493cb1a2c3b849dd85f627944ee49e7888a17924f2c6970b9a2d124eec5cd16a1217e42f87bc926b0bec49a86970b9e27e249ac2fb0b9e281248dc67b1026202217dca9b05f5201e137865b0bc90d9e2a5857106ce201a17dc2fb1455244e137828e8dbf312414b43eb8a220504283863d0c820c0c2a083f7030205da17dc67107d6144436f82fa92171a042e3c4e3249d0bee1f5851105f6171c475c5eb11b50bee17d887a91bb303c14a42fb85f60fac43885111a22195e32b8a8491ab1a5c558465781a20f0c32b81b90d02233646a85510e7e1b242e185d90d4e28441a188cd0d2e13ec59848d58c1a0a5a466cb8d0e7e1d0435386d3142225241a188af041e2cf232bc6710b7e195a45fcb0d105922b63cd86eb024921de07787818f361bac08f46d18b5a2c3a27dc4370c2d0fae17d88771b5a1b4446b82fb09f636b4368878116ba35cc1e18b5913e62cfc55581b900e609bc1f5873f11570a3c168896087d7154435586c911560faa3c0cdad147a1b4617d84fb10ee1e0445688e110ee0f0c46e889f11aa15440dc8de50da21ed2456c8b310ef144c41187e68f0313ec66e82fb07861e0443b8b4b13fe2e445cc8345037201cc2a783ed199215aa3c3c34500e61e1a43bc2fb09f61e040688d73078621dc45f8345115a1cfc3cb846d08d612bc31584451bde0a540dc89f4917f154455489f104de06e42b982950bb233a439f48ad8aa21aac36488ac915723342e1487787860bec27d8d730f0221dc66e8b8f0aa615cc2ec85c30f9e1cf445548b5836226b2455c0d1172a2acc3068c3e90ef337443b478199ba0f0c4558a5f13ba2a2c549834500e6153c1f687810e0e1e542b285950b2e2a5452a924f041e12bc91c8a7491570f0c522855114760d144ea807307da1dfc368c6a51c31183616786e889f728ac30687e709f623c46d682fb0c1a1f9c27d88b5078622ac47588bf0aa206e41a28de50f6a1ef435286d1115b170c46683e8915722b434b88aa903f09bc16a828e8fcf144c3f344fb89f621ea3e9c33519e913ee6d684fa8caf28bc34b8a1a89f721c4068860d05f60f0c4858913126a1a5c48d84fb09fa0c14183830b04da18fc13f89e500e61f4c56a865713ce0a4439f87390d921d1440f82af189e06fc2c649e785a226b24f2c69717ea2fe455f8ac30aa206e432b873f0e721794353844514222fa41a18bd31759246e17d887112260f0c485891b0ce216fc5a7493592260f0c4388b51123701cc3e98a8492270f0c17d860d10e20344489891b09fa0c1c136827f126a1a5c50c89e513ce0a4439f86a71bca28260da892a93cf))) (q (q (ReplayFast.packedGroup 6 0x2c263228a2b1c9e274459f8b5d05aa09e46468b5507b20f1c70b820f16560dac584834123b1385e70c812707d932366468a2a93a31a74338851923fe2d7c4e8888105aa132470b820f23c1385e34e86710a3247fc5af88b113a204e491449d18d3a19c428c91ff0c8a22c47278ab9110215440a0872916de480c258865d088a032458f87910f3a179491f826d0a3a385c4e8521f85ca487a726ce4d0add3fde1e38ff6a4a716a41a184cd14e91dee386877a99eb0f1c67a524d96ae2d9c25b922ea46b15445588b7516ce2e245218b31089219740dc826f0b5217943da8c3aa463137c728505b95622d9c5c491e51ede416a917cb7511e22d12916c51704f2037473352298c8a0fb413c8f888e5314d43944291819e0a42494c1b512511c36137865d0e191b3e36787bc975b061407c801f050e2eb2913d24b2419489628c91fea4430b94374521f81ba0a72384c0c9053d164613c8b5116e62e9490e83c70892147c06e8591053a1e9c1728709247e2af27cccf99165d48765a88b81174a2d8c6fbc4c911e11b7e26d8df7113a0cec06486de93a3480c1838acf0192081c22189d11f81482619d856a9c7f148471f520382ea060492351ff8b9a16fa7e0c5510b89208e7e0864110452b3e3388acf175947de1e98e42a0b703bc82d51e58b5216ac4ae4df9838237e28f0cb9316722df44b78343088e16c453a51b98b8a15442a98b8e9c3338645aa519d8e761b924a0c51909be03744a05185836603bc82045838382160a8b7c3210605459600d801f01cd456e224851f25da2b0e561849aa21f1f4c1ee4ff78fc2338e67185c29fb7008c2304fc988c609e4322820f07d93f1e2358ce70c493d8613782d3162539be2cb894c9c8f0f1c1f44aa9968e2ccc2328b9093bb2ca44f88aa9098a0d0c465c0cf05a639ba3bac27916b23d845bb43af93ba132459b8b4b12da391c214805711961dd41d74f9988520d046ab896509a615ac02b85b10f7a1b3c1d74f618a1e03740a08e669c8f2cdc2d8896c96132cac2d8896091e30f1c1a28daf16121e5c09386c911e20c1a534c4c514d120fe7238537107d39be0dc886099330b9c64c4e1995562d4c25fc449097d361e5c88b6d068a3f6c9764d5793ee06cc4b243ed8ce22eb4183801f07d932360a083210d59219e5548b41097f147c64692ec87db008c2308ad287d70d1453a42d587d60fb425f82d51ec2219a25fc3ed116212fc7b090ba897f0fb44588fc71c310fb625f82d504f219c46858c8707da059c727880985da0a7225fc3eb1f323e2425f880907d6355c6c38ff704f222045ba8b4516620cfc1e3924f1cde12bc0938b08897f393c37484bf05cd36b60ba817717b3010407344bf9b0e202410784bf04f204e45d644bf804612fa404cd570ce2191c289867d0a6e20221f5cd871f9228ac6d68d571f920fac5ec82d4a217033c4304bd98d2e21c443d8b8116a20f1c2328b3d041e22bc0678bd8a1770b9c3744f73955209bc5894a0b955e29047b9826f019e282a842ca3908ca28ea7e4cdad05aa3e263748e4f05cd36b66d68f61116136b634e869b1b0e36b45b08ff716bd36b66d68f611a1536b66c38d5704f236b484281270d3a393c7fb8ba1169a2df455c84651f12111c59c87a7041e1c247e48b6ea10b1a745d683ed0046342c5d08b4d16fa2d7c23284bf041e2ce26d6cd571b594206043818302ed36b613c882382820c1c6d68513104614221f5c1411b0e36b41f548098a2605044048508976b134c5da4ff784f20fb43388ff6a0e7176428e8572a0df030407c4d6b88b235aa832cac324193d8613c90011ec2418e2e58570a06b4944278500181b20a7a7fbce3b02ce0a7a7f6d16107923bc27edc7a70f2a36ba723c1410a26391a7ecc04302f13f2e2248fc98a3e48fa737ce6f175a006c011836d0a8d3f1e2aa827f0dd216346e58fc585760c0270cc5f91c3122fe06788be9c8f190422f8bad0036391a7e0c1411b5a20fa7b7c25912cd38662e58de184c6186216ac2d51a16144c3388c8687d7050428983eb0a110b5616a8d049837147470c42d585aa28be5bf86638d362dd216acd5705aa198c5c5471d819e306a331cd8710ca342c5a78e09088e0fb41e38127242a1ea43558fa10676378458443ed8b963dba16ac2d50cc6198434d86811c12393c6ab8d0b168a28bc1e382e9236d0b563408e091c9e355c38e869b1a162ac416a8b450b9609bc1e3854b06760fb238ec69b1f31005e0cf80170e3a4ba27d8c5550a8d3e9e2e58d669f43172c2a543ed9b5e2c243cb879b024e1aac37d8e6f07da0a4403680c902f219ec2b84f999b0e2d5a232c447078e131419f842908ca3e4e1f486ab0f2d3e3604381789f13111c90a4f7d8036008c1b64f779cb21a027b9cb2f067e2d0a7b7ce6f0ae13d9e32385550c853d862ac85571cb93bf629987289def0d542a04a3185b628c2738c4c9099a2f1a737c63f0ab22eb2723c0e71ccd21064208b8489970b545c544bf803e118472344b39c860c0203cc4b300f213546e18c06896712fc26584b2897f300c60684bf1765132e25a84cb177139ae1708e1089672f1c2598c2694a310b42178a509b0f2a0428b8671190e361c4424a8184f21fe253cce6b1502147c53c4e6b8a4614845384e6989aa130c5394e678606395e0c081749b0f361c1b483571cae) (ReplayFast.packedGroup 6 0xa3c39f86a714220cec24084d91a162cec3f68341169d18be1f485510dfe09fc31a826d05fa342c5b88abb0fda2d3c729862f16fd1c1e37f827911551bfe17e8e0907d220fc3d387070a2e192417e855112821a0468589f916ea1fb40dc8b45078e1c242278e4f159e132c37f470996ea3ddc5b384490e11250638384f08dff049c37f48cb8c8621962ad8dcc826317341ac81308f4f0fa417e87f91a091d7e1a984868e0f1a6c1f4875f089e192409c8ace8dff1c1c3d387cf0dfd1c1e383873d052e0a3c06486292412121a3afc2fd1eee0bf43af886511963822478c1b91405232e45583e90c920bf42a88d0b0fda2dc455d8b4f04de18ba455c2fd1a0921961f482fd16fe20fe0a0864908a22b3a3afc7f907d11bfe60d84f28cc3279c3da43e985fa0fa4340462d868a217c6f243e987d20b5417d83e90a7f0b5417e8b9487d30fa44fc83e90cc21bfc29f862d1dfa0bf47048d050aa22dd40dc84471cb21c2655884cb0ca21d7a330c6ff0a7e18b477e83e90cc110c696e84308cc309e432582fd1c12342c3f68b75168a48bc22383450cc21c247e346ff87d22d5a29fc3e909e30bf45c543e98d360fa4316883f0dfe111c17e8efd05aa2e8c685869d24b215bc2bb85d90a3a491c09384f10a7e1ea431a86c90602081c8dc46ff85fa3bf45bf43e985fa280c17e862d107e0fa434e831f149a2e8c55d8ba7037209bc37f8c3b10ca1efa37fc6c3173a16644b846c3831e33721f4c69b07d1152637f86c28a7f15445bf8ba70fda49645a785d91fed0fa613c864b1dfa0bf47048d0b16fe1fb42238b4f11e20f1c1a2853f0a920fa427748679a923f023bac5cd082118b617e87750c5a38245ab8d050aa2393c2658b8b158e27e45b38ab1037211143af462d8eea0bf441f8e090d3634142a88b71140611140dc8e4f157609bc32e862d10cb1bec708828e907f0bf443248018c6a05048b7477585fa192c13c87751002342c3f68b57170e2d9c6e1922e90471e4c384846690031dd413c864b05fa342c432869b0fda2dfc5b88ba3169e370c47847ed8b9a246a36bc65d0dad1dd617e814110261ca617685308dbf40d439c46d781de1fb235bc4450aa2323a317c3c70dad119613782d3117d0fb66738de485fb0bf41f682d517050fb616a82fd0ce21a745c9922507da1ca4593846487db0b5417e8a851c9e2acc1f68a4504de19c434e8b93244a2d1c5c88b690c5e2ddc1e386d70a9a154c5c785ef0b1118be17e82d50d3a2e4c3178671244a145c0a084510c06142c1eb801d210118be16a82fd07da29145428e4f15662d643178f6116ed18be16a82fd07da20fc54243ed8ce20bf416a869d172648941f687290b8211961078b7715522d621f6c2fd05aa2a147278ab316d212f432e80ef07da118c9168775024e456a1f6c2d505fa19145428e4f15662da4077865d097a09e4338869d172648945ac844510462ddc1f6851f024e1fb217ec2d505fa119431786b70e52200443d8b7510e2083c50488670a2e1b7a433cb45116221ec515836b088e0d141e38a110f6a4944277851d00620d141e391228d6f18bc23282fd0c8a0b5433886b70a2e19f42eb8801104621ec5a28b750a7621c41e3803116ce2e344fa852722651dee6248a108d6f18bc23282fd1002208c43d8a2b168a2dd422383c70ef609fc35b477b8aa221c45ba8b8d16ce2ac4293877a900318bc7c447ed958613c2317c27908ca0bf45c38b450c5e1ca42e08b7516ae1ade68a88f08c5f2a0417e8465170e09e4411924c88cb19c428c91ff05fa22c4727846511022e243178efd164e2d5c5ba84470fd918be338851923fe119444282fd13f206e44588e4f156222045b3862f16ae1adc91892348fdb32649298b308c5f09bc2a884450cba18b437d8a1c8b23339c50844658ce214648ff88b11c9e0bf44fc846516ae17044a08bad04ca416a232c2fd0ce214648ff846516ea2e24440844724a62cc409c8fc888cb0bf45c489f91162393c558872916ce2eb44b38f6f04ca461217ec64505aa19c434b82fd0a2e19f423285d70c5e208c5c08b5110f628141e38591149e06e43f686df8cd60b3c36f47ed8d2e281452781b9170222bc29d851f006244ca2c8cb810b8216421f4c7ed07d11b5e32e8449244d18be72790bb15020bf2232c2fd0a2e1a7433891ff11622204727855115721194593888516de09bc32e86b716fa147c224862f0dae48fa35bc517028211448b7850b100247da232d22d0b82049c0a08b6f097e2df21d7c6b70f690bf61d78b091156274434b82fd1702293c90e8f6116190bf61d78b091156393c17e8ab714923d845bd42fd9c9e0ebc58488ab13a20bf464c84c910ce42144ee84651ec22a9a433caaf14820b4c50542fd9156274458483af1c9e219c72686e9059e232c6fb82fd2451232e7b98a3a90cf2d0c5578b6513ee29041a284b111950ebe58488ab13a21a5c16a8279243a393c4338a5f041e0eba52fc551041e132452f844711e229a44af85b11651297e7cc8b4290cf19141f6812710ce2d2c5b68b7b0962361a433cd1514be111c478886694bf2d0c5b28d57068a111452f8de4961327444114a6994d20fac59448ab93a228ac5ae8b3f13e6393c5558b09147a06e41378c8d16aa22ac1e3873f0e721a9c9288a11241a0d045a9820f16553236584883f1455)) (q (ReplayFast.packedGroup 6 0xf124fec9fd1732082457749858c8e05bc20385d3130934fe93a8d3f1db549d693a81e303ba445a93ad10303de4512932cac305dd498e0249262842b19cc11d8214a4c7012c0278e9c832f15140cb525f894233f292ec67b02ed496e324866f0a1e19f292ac573031e4962929c35b0a95492601d8086a337360c1978052875f111c2a883450aca0f1c1d75083808a12024a2d239088a492217ac30f04e60bd20aac155128a054c83f425b8e62096a82fc5d10a953fc628b84869033113c40c415582aa25127b4c155029e3da27efd19b0afe451a19cc3d306711d562bf82510ea93f765cf8aef061e2ad2410c09900b107860f088209faf14542444f7b868215927b8cf7102a6053c7bf4f719ee205548414ea19d423d2a547ca8f1e7d3db67ee81511fdd3a867f881511fbd2a3e7eb81511fc91d0e7a48f3f1e96108c0ce8329070e1d0a4a2cf7b029e3db22cdc59b1d4226f44e78593138916d64de8945037224ca2d3c1b103662a3a2cdc5b50b4e26ec2cd89b68b4f16542d389c28b6b168c2d785b518cd3a867508c730b3e31a2750c5990b5631ea74bc5b118e51cce0cb86830e65041682f8e97020e04147824e97a0be3a5c08d8ea0a0bf046408b810320bd493693781d0a47f409c1c8901e9fab040c7ea523d95a6086291ac1eb0afe0012365c0190d9548c603480671ed51b2e010836e8d1f1a3c365522f8ba61502916c1a3039d48a60bf81748fbf00f407347118fbe0dec00780150e21489e5c6819511cd487e05a80f8a43b143c6f444338146097402c4415882a10ca904c55b0b19480e33785130b7d22b6456846c941f283c2648a1a941b13542678a0ca3ef09dc90f452b8a5612428f0c3f5087d476672f80bd004946e62c0857d235d289e0558a26801301240044129825246e466091d90c6619e428351d98c223304110802324be0f5a8dcc6ad006146d693781d2a19f0f846e350c988360cb41bc502fa19e432424b902e9ba3143c6e851858c1e2a828b7c8a722b72c2c4a45133836a1c1a826ca9305090a9e1ae8d52854b0a9c152904ca24703f407d8ec4a10b09c42f2508181de413a82dc6490c8611cc14f50358b1a18fc1664261849209823e1c51d0f851f2604087c8826314540984dc18cda321a43ac5d510e921b62e8886c9157144c4554d098ba60dd248fc50f123d07e601181f88e5f012c6e0440d84aa1cba205c40d0cf6102a3a1c5810e8634222b6c7b70ad91b0e36185769fef01141b64fc9888e0334233925d24d53e66021804502e5149640885249f1303d42544f778aae0d5c2a04f7381e6031a6e6cdcd0a9530f60c4850a961b0da45864bd3808a039a563cbd3158e30f27b0c18102e53bf62ac9062943b0b8450e4e7183021ab2116c209045939ae1e391b68feb1bec3fa86649cbb0d5c2298486878b063c1814215878a014c10a8316915704fc4554e5988ae190a545ca8b07ad394e10482f48eef00d43bb4e1b84f20a7270cc17702f6361c05b8187008a014c70bc32f0049384631f85708f8710743e14df7930a152a6f2c6470cfa18dc2b84dcd86da155c2b84215843a08526c3c023030e360e04880529a930b2c0c582c685c30b84171893698130aac04d4a5587ae142a1f4c3e914aa302209dc13b0a0d33a64c189b30852263a668cbb50c85326e131861e96a72bdc1048ba494632d4c4a5482194623b3441090f6993306c43ff4c8da3f235449024c77871e0ea47804c218ae218fc14d4c1d8ae218fc2ab8559053e306e0698024981b0bb414d4c0184f609f40124b0d86ae2c325dac28117691d36021874c94c312843214a3194c228c25dac28300492ece2fc861c975b10ec30f4b7b9d46125c7914b53861e254a5a1c4cf09aa2eca586c0dd14d12c2657a830f15752b1e2918c1c95870a8414f827705d92aa68a8911b03ba3c12540ce71176a3032534ccc7053e09ec01242df85be290a530c1ef03b23b8252fc0dd0541295e1d8924e88b7116c141864294a7063c0c682cc9477020463b4a31a27e208477c4a1d949a0b744b84a0b95760b5c4b84a0795ca0c3c55549f781ee12b20fdcbe1085230020f0c1e103fe07ec0f48ede817302e405d864293cf060c0ba47c98a321f224eed2250b7e144c1ea42df97160b7c4b349d186ee46b24a0c9b30382316a455c45f0a0d20fe0c783048fdb29842148a568f4f0b8451846b1899e130c5a943f387e619f2147cd83051d14fe32e8449078e149c358853e8ef712a40c684a48e1315442e146ff8b2e31ea36bc5ad0b5e169c4c0453f8a4e14fa317c7ef0cc9164618f85768a7f112491e44f18b2236ba24dc4450cba03bc36b849b024e1e7c0ba87931935132e1908ce887d3111c2248c0685fb145c24142d589863082142c28505aa0fa417e82fb18a50fa634d853f050b0bf4704862f0dfe0a1c142826d0c820fa428b84f1099612bc24184810192036c19d87090f4e009426b834f140d1c261f486ff0c82145c26584af0906036c24084f10c5e09e41428e5d09ae0d3c52947078ef60a3a265c4f10e0e20fc1f485510c5e1bfc13f82790c6a09b417e84cb1a1627e45ba87ed03722d141478709078e1cfc1ec86a705d633448da84d9166113c631784f0907f394c1f4462f8c5e0bf470447a78372386c508462f8d360fa431786ff04fe18d4136864105fa1c1c73588f10a2e) (q (ReplayFast.packedGroup 6 0x3d5413586131e9e0cb47a5400f801e0ee41f7400b80960aac00592bd0db64bc400881ca8017002c00680f08d8f285402c4691883223d2345c2470e01182e034824d25790dee1bd85790afe04ac79f44fd8afe3d52007c32909fa105c007837902fe3cdc0c189ae801f158c01c83290ed619a46e383df001d16f60fb81f11cda0cb47a1400f8ee61b043b8868b09fa02ac736832d1e86182c00785bc8157029402c400fa572105c02780ab001e060495e82471e8d0c4e189837a865b0ee47a883c91e923cf401c832d03063d4c19484fd082e013c135817d02fe060479c8f3700ce02cc24b83790ed619a42f090cf033e3d340948f40865b0ee47a883c91e920ca427e8f570af626e42fe87710d163cf4771832d0b7607d432f92651e890ee621384af026a0ee403144fd87220e341c28e6d07df3d441e48f48801f15e40338f3900d63d340348f411986003c2bf8f571e7e17cc70683d91b9613f4549432d8af63d24771838913720c4e4f285bc84c30fbc6bd425f83063d4a124c57d0d8e000400687b0801f092430280ab082e013c1c7825f13720c9c007832d197a0c4a12fc69104c2079479f86050156092412f8223082e013c95c92bd00d2372c7a04691871e105c398873725721a444dc8a27064e0cb465ec3df07ae3d32399c1df1e79075e39981d6989717346664b4396863c541c891da96870e141c58f2a95032a0426b8b4295db0bec5ca415582aa312a559cab3061e2bb2086c10d1d82436c084903a821b0434085811d20612c265848baa97cb2ac41878aea941f36846cc83e7199d28365068229044a3d7a506cf5b044e41024ebc2c904c522965068a0e9137275c45280cf1135275e06580cd13ad04ee289813a94bb112467144098a3210223b0c76120420f947a7476187ce0f847a6440f814a1d8420a42c9881e32f4322864b05de0b2433c86470c92192c2e78e311a0e364c72d8e0507921f1c9468cd91bfe382c70184130ac60f9c5f280cf14b9396e1648e31022a341a164c2c91cb53b1e19489b897f72fec6344e5b8c92192c3ef4d2b8c961914177440f8c8a192c177840f05921914324864b1cb63b1c6598a1d1a553b1e0b58c0a9cb7103c16486490c9638c46b68bd9021e32ca718c6450c962872207c40f1cb600b432286490c96088c1778a1d19b2026470581f710421aec3628075029a03947184dff8c8a192c6ff4d2b81fa05fc6954cd98c8a192c1778a1d19b137fe1778a1d1bfd396e322864b05de28746c94c0b808203a240ac04501d110561f084148d8f094c0f588148593191432582ef0c96191450e8c0b0c96364c0168e5b016a34ac00f86350c92088c08180e51ada05340c0816b059237f466c81cf013201d46da86c703ba0aac97881c29cb7302c718c64b0c8a28741778cb301fa043c9494cb38c8a192c1778a1d1a0d302e00c8e3093b71914324864b13b6302c25884bb14dd302e4ed86450c9632cc60549db8c8e19144ed8c0b096a314c0da89b293b7191c3228649096212ec4ed4e33830e031a718c05b197932ce25a8a86881f0e0c2078ec71c66396c7188e41072e4a246594e339d8e3b3471c8e2b07260e5c71987c719513b36322864b24e60bbc322864b143a3804705839719413b1e322864b05de3b1c1d186450c9628747054ec7941232f6322864b05de28746504a098706018a207c383081e0e6c1ce80631979103e1c1840f1a02109c504838f075232b2207c5cf084e0e0c33c86470c6a19243258ec706d6103c11f832f06e2006c11083c500613b1e1c18e390752018c65441ff83fe44748aa81dd1e0d07fe0ff81eb03be3b320ffd0f703ee3b820f9c1f3220607fc76341f383e607d477842a5859e0a9415452cd860e061c18052cb8f8e34da76ec1df03d63b72963d2c3258b42a40f58eaea58707dc0ef8eb0a57f259c0ca888a9dbf259c69fc69712e534de69f8edf1e4a34da95dc1d105994ade0dc8a04a56724dc4fa89689dbf34fc0f881f703be3b7a957c4490931495e0969256a5572cf434b8b30a54b0e441c28f189d3b03ec74e52a3821e407294fc01b00460dc294ecf2d072e47c20aec07301a2057294dc35d1031485e1388b1299c70f1c67184ee89f7173427d4ffd8452089c7fe50f58baa485a7bcc63f0b1135e61cb8d789e4b07ac0fe81f721e9324e20d8c929d9711f42a54ea18afe3c9273bc1531ef139d66cd87fe9abb35747504e739cea3b2c73982251ced3b2e11382291d953b8e79e85631e913b3e77181df1d9d34de69b8ec6a53311f41b84ef5a4da0dca73ace751d9208ac77a43678ba20d9a929c5d124a50a26011802105114a5e2e885409b47173c2df470d88920f1c38687cf0b8512ce28a83631b4621b210bd297042e12ca94bc0250292397a609c69b16cd2a0e34d8ab0941332f45048e5a943308cc9624a09872239224edcc13036a265a49ec93d150606cc4ed48b5941222d450c4899836a226294ad2ab1335302e32386490c96302c4c981b514cd04560888101022a191432582ef252734ac0bf8d6ca5230ffc3ee45838cb6160a3dcc6490f7113fe0da82d104de23b219ac33509fe0f72947c0b900494a2e0c48504a50f2b4c10d4c9f8bb2327a942c217060d1a7e00d869e8117010404552838b1e0aec67e528184f60a6a93fc5d31acd49f62e98570a4f314e42b743c58312) (ReplayFast.packedGroup 6 0x164e06582d3023e467461f456985ca499a184c67b0612234414f45658c9630046c1864283ff2b1c63141f38aca164c2ce897a83d307fc0f481f28acb25f42d489b683cf165c2d289ba81e303c42d981e70b5a168463341e78b66159463941db83fe07cc0f381db1db515962b085b30dfd0ece0da83b3052d14f62e78c4a8a5f14ec0c7857689fb1ff42a34493866e0f6a248c51523fd123e24791712272077479a448f9dba3bcc0fb9104890b121424792c5092215146944491a20207ac76c448fa58607dc0ef8eef0a8a3baa242c485216244dc2a29134890b121424781dd217a15148b6448f9d8a151479944859a3645aa21ac0d900a9108e1a29132881f300414f440d8a8e18fc14f43ef868a15921dcc3651b750ece624856886ff06d4476437d86fa033406788ba86fb23dc0658a6c8227370c08984cf09aa300a0e2c1c51f4a3e3c1128f9c8227370c6138dc30992301a07fc0ff1fa641740898e9e81ff03fc7448109202103fe07f80fd1e050dee2908c248697191c6a7410d96860e7478f4105820a0432189cd2d08d90c261ab836908fe29a217ac66f0a220ad6325867c84d30d647eb425f86ba121431e8d5284a7082417a424981be0a7a0fac02524220d4c7f841cb8ce21ee20e4c5d51475071e31f82c6838b07148bb8229222d07161158227221906960c38f608337184c134411b87ea203a08bc511082503c654c87f11baa2f7a057c4972049015613c829e809b00bc1ce840e802b48b411f400f87ba0f5c288850680170c0c11040098b0e190a002cf4b00123cfc0058f3703163d1c128800f1e9e05fc79d80a9002a39b41c88417015e00140f58f54802b00540314027870a1e2200ac00f1e9e105c0058f37030a3ce403380091e7e01340bf8f3b0152062c7a3825109221a2495e92b9031a3d4c1c186910bf601547a8848f0a7a0dfc402867f0af217dc7ab400b801e3d3c20b80091e7e013400a8f51004e3cec054800b092e3d4c0c781891e8e3ce41288067257a4ae40818e6d00c601561c183b51eaa1d747a4400b801e3d3c0138f3b0152105c0048f3f009a040c736800b1e8e061c79c8067015e015495e92b914120dfa02ac0af001e3d3c0138f3b00163d1c0c78f530a8a105c05480091e7e094c7ab805507060dfc3b792b90d121e3429784350cfe17ec2fa4055804e3cec0818054815f002427e8f3e8017003c7a780271e76105c05480091e7e094427e800a804f003c7a7841700123cfc078817d030606047368f391ea63d1c05284970d4500560078f4f082e002479f8493020e3cec078817d030239b479c8f47014a1a8a007c0091e7e3d5439980151cda003c79d80af1ea2009c0838f36804f009c7aa80091e7e062c7a38f3d04a2067408b81c4815f00543e38e6c804f1c4c3b980af1eaa005473680091e7e0e0c1db83b31ea23d2c7a4857f06fa123c24980271ea5045e2bf8f4a815f005402ac0631cd9009e0c68f36802b3d540048f3f00aa009c0508f3b02fe3cdc0c18f5303023d1c7a582ab03d615fc1cb84970eaa00540e3402780aa002479f81eb1e9615fc1cb871104a23d1c0c0818b004d015602a8f5308423d2a02ac18d0306009e79b81031e7500260e5800902fe3cec0138e6d061a0afc7a2805b003607442bc805b007e3d24031838302363d443e38f4f1e963d5420b83291dc6181c1894027801205fc79d8cc51986072408b8f45057e497c0fa4009804e00247ab80551cd9002679b8009039e0a8c7a580271cda040c79d817d0306060479c80af1ea63d1c0cd87688013006c02d8e6d034a3cec004825e834b092479b40099e7a00b40d18f4100d206940e58f3b02fa060479c83091e8e0bcc12682b50f763d547a783a9014a106400442b59e823cf47a18239044a24820cdc6d90dc228943b982b50336068c79e8f410e4e088c11282631e850ad60e885791e963d542108397077109260818e6c83970ad479b82491cda016c00d81cf1e7a0afc0e58f44856b0ad41248e6c865b06242b742b581da009a124cf3d03ee3d520e4cf51056a04640bf8f3a80ab3d540e48f3b02fe3cdc08480548393045c02acf45049217640e48f3f00aa3cdc15f81cf03aa069c2c4424988463d2a0e4c57d03d6094c0e48f3702fe3cec0508249072e3d2a0e4c25302063cec0be818303023ce47a98f4700ce0aac0e4872b0e26028c350840d1e8501560818f3b03063d4c212804b06f601547aa832d06961f5c95c8f4b0773125c1bf437b83023d1c12a81831ea610940be8f3900ce14a43508f55069706047a3825503063d4c3438425065a17b42fd85ff04d63d0a196c57b1e95009e02d8f371eaa0074013803f1dc60cb47a48f551e9e0e6c7a5841706520dec3b5866906920f7c1eb8760865b003c79d87c7020e3d420fac1cf003e03e20e5c1f51ea9003e0e58f4b01e23d540078f5107723d3c939805b1dc6006c0bf8f37092607447d88183095626720e5c17f1e6e3d2c07881811e8e3d5402d81cb1e7a3b8c00d81f10b7a3d0c7a787bb0f8e060c0e88f571ea212ac7a985751bbe124c3438c2e83970f247a8927307723d3a078cf3f1eaa03c47ab805b1e7a00fc0ef800f0e863d42078cf3f01e23d0c7a58f5503ca003c7a883b91e9e49cc7a48329072615fc122805b004e3cf4771819d0695003e7aa87c71e9e3cf40078f4a81e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13d61e38449025a2a7c27a4da1901e0a12297c52f19b9164e0ca84bd0b251b7e09686de9b3717cc92c4d9984121f926afc0c707720092437c18910dd0f3627683cc99a7334c6af83e307c23ea26afd1a307ce3eb2669cfaf23660f948d24179a5c605e25e2c18724f112262438489089e139a5e1c0dd1c35237646e856e834b06942b74b2b830a48a23dec0dd0f7925f64fa8a3891bb061c72b47bd8c8220223b8c6db053d195e5958b390cae2ccc5988d530c8a13245e18a390ee22ca43f886c311a62cd4068895d036a16644a687bd0f7e1b4c37d88dc8ee30d144be88d30ee21e5c353895d036a15ac3148cd292fb19143f8881912fa2ca25e1c65713bb09e44bcc321078a15ba398c5d50569195e39888050b8e354a299c59907d503ae29980eb13b918be32b862e8e632cac3988ae1165e2cc45e188d28f83153c139865b0382166466f90730f811cc66a986451abe2ce42e6866d1ac243d45708b33165e28e44f781b90d8609c439884c905291cc65e289790a9e033c3984295888e033c14a87869917154c6454d938cda0b2487a4b3996721a745984d638baa020411f4d5f96522cac6a98b3312fb2cbc2778b368b2b16bc2ca897c92f7168c4bd4917878e245a6a9cb3b0d362cc2277c3c7068a111c92784af1b5e1e5c3c886c924a21c2483984ee875f0f1c1a283af20e6245a5ddc01f1fb51da63b48bba8e6f0d4c39b4033806608a40cf807524661c9a60dc0d91835353e0be81789a5b17343b34d2981ba1fe43208ff09193143c4644d1ba58e42c476281dd2179341e27583d499b3174c3dc4c69810217541204bd581ba3fc4320829c979f173c15a4bcd83de3bb2544c0451fb129ee22492569307260c53d8c690b622f5253dc5a50b322f3a4c1c983137a165c4e24827904e3cbc6d591f2924318fc31d864119fa1632413c82712423c8a417cadf105d29e60c6818b0add24f61ad92968913145c244490f864649e245ac8b512792406480815302a23fd2480c005029e3e1247ec90111fa149c48749cfa1c242840a79018937729e45448a7a8daf192403c8e628b73273c36b8dd9179a16e44dd49cf99b22f7c74b89ce99b3375c6ec85ab130522761b6889d1abe19ec6b3836e86db0dc41b685d11acd334e3b880d10529333e032806b1ee92fde4c78bff0b562fda662d211090d1d663ac9067083a41aa3acc421083641c218dc31b05e61d64953813299870bcc57a4cbf8cde190c65ec45f08ba0092536c63d14d9324e25a84c71335320e20287dc98ab11f407245ff8bfe3bfc3028f2e8bff17f42ff8efa96f72dec799425d814607f412e87d095132a242938a72957f2afc62a4bbd8a42147c5de4c81a4d219923b3c6490ecd31fe01e928e928f4adc4a381b3036a278a63dc92b0d3624ca639cffd00091da624584d1097a2f1a3b0c7690ec1206e03480651f2d0f361e6881b219108166cd8204989b174c2a58d09197d0fbe1a2885f07dd2eee2688bbb09a6309a625c63f0b1530565f98830980f165c2a78f7a980716644764be38a9e06d4398c5990e612f0e0ca84c91f912efe521819511652ede45387410d9a06549354baf89a62eba3fac7f5114d2d0e0da8966967b1b0c6854ab3831227da463c0cb11a503a6010801d01d1230646388c111cd2a660cf819d2279230618788c0951b0e0c02c4a6d818e219251dc69716a1289e7fc8e7b03fa3fa2512cff9224640f250ac63f05952836138837e941309c447649e5857212a24eec4570a6637a40c284a6939b01fc07046cf84a2093489d44a38d9e2e1a14acb0b052903ae66984a3030a03aa4dccab3172d26de31a863b0c8221aa4d7c6a10a15262e061814a89331124293849892ef2b1c62641e78b3a079a490c38f254921467929274842b19c410a441783c621421e6c41b0799009e20b802685eb175417a475f8a2a1d7a410c02910411fee28787fa92370194918449b896e126a47bc66d1b9d23d62e78a9691c31f644ee485184ae214246bc66f1cb1234629b8a9a8d1b0a045f145ad8b5a358a343cbb71786148c5df43a780860cbc1fb836e874314041ee439987123b1a1c3c6870d1904360868b43072a0e341c38f12821b04341d383a107323c721d3d1d1074e3c42086c10d23a522ee06d80d510c91b3e0ca88e0875b1b3c1d648198a264132407c5cf0f711fc63f88284900b14cc2b7818b19a51fc62ea891a85630c2c15847d786ea07423ddc5171031080e2d181c1040506b60e681ac8f6309cc15847838baa35ba086c10d23dd1dc6068846c8e63159c62487308ed31da463d85e718fd1da62ee85e318f11d8663e8c830bb632023aec53502751d560d881b315191d0e2ae82208e6f14542404733808a4a62036c06d141a3d722c9c0ef0b251cc6138829485974934165472ba16a411c0818ee08d1f113c3bd4347806a0d1c34780768e2712c468f41e983ba07dc8b041db83d2076a308c6110cf91c4665f8d528dff032c06788d6851f09c414746a1a516052a303c6070d42262a370c04519f60dc2036c06d141a40fc11590508db7006c00f80e28d47007c0118f7d06ce0dc2350c9770c0e0cfc4bd469181b2034c4324689808a1e0a334c22b044e441a303cc1512ed17de06888608817104c28883dd081517b690f818b24f116f61878b3c8b6710744e645a980d6324a2d0c7fd245d) (ReplayFast.packedGroup 6 0x9a603e84cf0cbe318403e84d509ae130c32f82eb0f4e13fc25785a30cbe2d9c5988269168a1a046f78b7507b239aa27fc65f00fa12bc27f87310e77133c26a8b568e63145c06e87bd090513fe03e84cf09aa2d5c03e84d509ae130c28b871700fa135427f89668e2f2d9c94d8b3089ff168c52184ff17050a461488d2080fb01f46fd46d1836a244a328c5191d3d01f603e8a828b0706544fc42919af20a6a101c26b18d101f6479829100fa168c10142b384e60aca101c2db0ca2199431785cb0fe61af438b865f0d362cc402b86810d862e142a985830406176412b86188c5f1a6c4b3429180fa0a442d18e771c3e0b6c32f82ed0332437495f819516ae033480a86810db61b0c0e988408c4b0d5c600429180fa0a442e5865f05da3082204c17111e90ce606d80d50ff90a4614882850b4619443d386650fde1cec32f869b1a0a27e44b38c9915d50a4632f807d0672168c3d382ed1d3e144c28c829109d246f2148c5a30ca21e9c33287ef0e7601f432f82ed189a00841ed91b70522102219cc5171d3d094e0e0914c80fb0bec03e86510b460b6c33287ef0f6e30ec34d89f90366259a03ec81f00fa197c1768ac3053614c431d827b11ea01043cc8731010901f640f86510cbe0bb42d182db0cca27d43f787b70e9e1e4c3e68c3b14be2b0c064807d04a606cc4f9862f13e1094e4b0862f12bd01f62d18c3b14be189419d82850cbe0f7c46e825316ba1b449308ae11aae0ce403e49f58cbe3034561872904f623d40b88e2d0d0127564fa92b30366275240fc5a30ca21e9c33287ef0e761a6c32f8d0505f6259c0da881e967f30140714409967e0f1c5aa42918522341203ec07d0b9a10dc20483c30e121f945a985e713f901f603e8b5091bb19b446e4e2d8cda2f3a60ec5d30ae218fc60e429184de0a4260ed001183937a627391bc8b4319b44074249998e1684917863f049135562e98f771a12152c1b48de8930735545c145958b2a260a24cc65509312b8e31e8ae2832f02a40cb43679ad60d9a586cb0d1a51380e23b8e029c3319d470c4d6b8aae3962667c067199d1d7e229875e800f013c00345a9809e16a2397c09f0e5d31ae1cb92348d47006c351468b814e1a2a0ebc0a703ad2b8e19b800e91c302444704a73808a1e62534c01d00fe011472a44c78c820a6426349cd87ae370a496c33111ef01141b947318a2a1cc23a5c35f069e331c3258edd14d211dc47b45dd8c860cc423b8ff680fb2b8c4f8404780fa011a2adc55b1ad5131e3af827b16660ee4600445d830215ba1a6ce2d0c850b5626a82d48673156c1a6845d067112d6011921284a7094c5b14455898e12d453943598bba31aa134c3590a2a17543a58269125a114c22a89cd1ca93b8e26c88a89cef0d747d04da18ce23682625c64119fa312a60cce4307891d7660c875c9243051c285445f8c6a24820a2c45f0a6e05142864a8f951e3da473b907a97ab0c8493c4ac98c9a2b2214ec0dd17aa0a7476ec35f069e3002347c4d90d1d2d4e5a98a0496bb0a6c15080d918012d2e60d829e84a7094c4f94387884a0e1a129cae504a62d72571cae304a62d2a766c4c316091dc613d87709d8f0d145a848fb84e623ea564c64f0ca22b22760c69b18ad3a7e6e086809d2f370c4674e6d8baa1d9a6bcc35704f62cca40bcd79102e3c441cd8f1c98ef31dc781839723512b66349869b15b1396e327864d16d539661aa929697c70c7c3f38adf17c5395e05c80e28b4723cc68886c30d36259c2d18b849c0702ec5e94dff8ba60902649c0b50599264e64989929bd32ccc5344dd988760fe26ebc3690ff93756944854a98bb147c62e4b8f971e2d645b48b91168e2ddc2228ce38aa6338a602d243017121f6261887d1809371e29b856e957f170c2ec925888b7490c22d497b889e12b23aecabf186d115e22b875c8b5b120c1d884868b2b16b42ca85ad12f5370e228850f135e02dc285419181ee06426d5c69b116924ee494893a99e7010c0bd4cdf979600924c9c9910976264a66eccf30775331600d829f008223d2614c6770c3d305666e868083f300740fc4be384ee1ab41664b3381be2cca5e5d08309052ee626184d518512cde05b814a966b13542618c248dbf1b7c4534b3381ae0092596c1cd0b192ca605b80e295c328e42b488cc954f1a1c2908527177128e6349856925e9267e040851902ed23762e68d608b7b2a9c2de8ae08caf30541eb44f584e6082427a45698ad2393c32b47c1830a0b32356c1850d59195e6a98657164e15a459c86570cda23746d087c091bb27742b447c1954e267c46945699672354c3e0856924422374599497d8d96331246ec8dd15c228e459a895d12fa2cdc138859905ba23b246ec5ef0aee1ba415d858e8f83354c85d86571652195c5998b3915c22cb436188dd11a62cbc3e08aa6965b354c593865691bb145c06e88c791ba06244f345698cda195c59c8d53101e2ccc36185690a1e2f3c4634b298a6e15bc0c38dd08ad319b440785690d86231e5708a39166a25744638be28f832cd43e0895c933f2cb451c8593166115a6336880f179e14545708b290ad211ec4cf4b298d862cbc1ec88d30c9219b459a8bcb089e46d40cc8aa712ba07045948b3716620f1c0ca90b69797257455387c18f8211245964a9f8a3e112466f48fb841223ea4bdc97b1795)) (q (ReplayFast.packedGroup 6 0xa440118021003a1c4454084e910be14cc2048ac28a67282c1768f0522a214cc0f591bc900b1394089897114162e9c1768265140609648c4407380e6201440449338ee20882404c86f05da01f4505880915e923ee336886a901323940cc8bdb20fe04b45bf474f97ea13245f3471791ee0a7a299c9c5129e25644e5899713561fa4499865b0aa6111c47d44bf84b2280a258c4d51d990bae31f8a6c80e72cf4039824980fa2aea039c07304922c1403e84b105ea2e2c17584bf10122bd2175c07304922c14258874f05d512c603e8717172a2d845a78b8b173a2dc42998ba287d7111425883ea8a67111425885328e2f0bb438b424980e6342c716850f00fa092454f4291a502074a124c24905da0a4256ec1c1210120265bf88e509ea202254fc4bf15ea2aec47284f517162dfc404cb9d16e2153c54f44f589ea2b2c32c8adc89eb196c32e8c30875f16641d740738cda2fec0398d0b1a5a2f22039cbfb101201f427a866100fa09f4320850f135e01cc4184bfb90122fec3a782ed05412fee31f8d0b0b9618942a0480997f620243a7c0c900fa2e2c55d8b9d16e22bd45b0874f17452fee404866d1a1601f46968073a43e022c0394a138b4619943f787b703662bf461d8ec092234ad41de44bf897e310458e812d1221130e16a81b309aa130c509499b89aa130c4cd4b1983662fec6684915922a2c625fdcafd17f52f2603e866198c2280c5768b0515762e745b88af504e6196c2a7866115f9264e4c989b3134612c44cb410d821a354a388c7fd0e212c1603e8970923b247434e890c8f6b31e42cc89ca8d4b0b5434d8c2318761ed43528bc90986284c5828b19182d308e2618c2289eb01f427a4087810e05e26abce2d1a151ade32e86b68e97233c464874b09cd3546432905a962f220c36d8b16832314e419181909a9b205c2b44d4797061a745c94d3b939a1f4c6e14c8f972a2aec5ce8b4f16c22bd45bf8b8b068a153c32d8273088e13246474d319ee23db40024d21983a0a12675cb4f068a3182668c56b1422153c63c4c0f9a76351a039c1991406239455d8b4f16e22f6c0398c0e89eb280c4728abb169e2dc457a8b7f09ea2e8a65fce2d0b9e05c41204adb8d3e0cc42af445d8306117225fcc53188230b425f8ada8bbb0a642ee4cbd8a6e04ea645c0fb1d3511fe23f867c98ef040c7e64c6998e63fea621c3311b4d30d627283bc873f0ef41cf8568962f157c58b40878086021a075c50f01d52f965f28b8c97bb48fc7454bdb97ba23925d8cbdb17620f1c5e04c2188fa27c260dc06d01fa39ca43ac8751bb527c644189f08c4b0da43124a0793720d0c5034c0d997a141a043c08702f12f5e75a8bd721a530068e691c9072e3c3a5ffc23f02e20ad25f5cbeb16e52fe600e8023197e0f625f5caad061e2b9a5f4d29d075235447904a07940e2d8a216d20b08592f86007850c97bb06545c54bd7871643525e8c18503160c0a5e6d2eb18852b1e0398d7092ef1c245fc85c286b3176c1ac41ff958e07fc4bb851f18692f2626184d517d12ef628f8bea96a7335c14f49138cea19bc33980532336244a260d1fd09823cd2587c4ff23812a9e1e7838904952a0e27f85f1091d29ce14f8a258c7e49f23f4c7e9139526c62768f28931b43bc1c890e890eb28940878fd49023062c719439f8a4a20441cf887486e300841b84989931210a4217898c931326c4215898894cf151c20685590aae306a216cbdf176210b45e34a658a2e14641b54a558b9615642a04799881a037c27e41e983d244921c6c38d14c91da652a8ee0872b0e543b444ff8f3213fa1cac4d10729047628a8410821304248a8810b208d042608e8109209515ee2bd857d0afe46c22bdd14b0af6455a154c2a91dce15ec7794a65a35636347824a55a2960e448a746ad83161ab251cd0f11e62040c83b49f593ea353476b81e3222927d68a18bcd21fd27ce0228e5693e301141b849499dce0e3c77542a98afa3a82152c2a50552418415591529227104c1ec488380420074071434d8c96032414c834c904f192c13c8cbe8d0f2a9c3438bbd17911e665eb8798902f205c4134875902235d22ffc5ff1e6913061c89206872b134c2608c26871b0e54781838d1e010e561ca8d8890bf335c150484186c610e240fcc771e0e46ec1c891ae8fe706342b747e9931e0f1c4d547e5878e3e4a3dec34310be2c3a3cccbd117c11e3e2148bfe8e9f2524222865d04e6322a398d1b122ae15fc8e047179a4229cc15044ff91062f7216dc66f05b5133e3fe8bb51015094e2288253065e142a25dc9c910ca334222acb45068a2d5a184c62708d50bae2ea829f05d618fc77b42eb853e103c31f887485b7174c3238d30849f19bc69840178fd21c243f2824f002d09a622a8a650976299a124c30904920a7c72e83691801094e2288a5480fb01f426a8b8700fa094c26a8ab084a7094c39d807c84a709a403e84d509ae130c12985a313f22cc45b387170f1e145c2878b4511b62dd403983c711e60a9c0448ceb1f7d09a603e84d71472130c26a82db0c92094c257865f0d022d9c336844f0f1e2d146f78b7507b20f1c5ea89f915d648f410482ed22f1094e03e84cf0cbe318403e84d509ae130c16d82690c9612bc32f8b671662113c3c78b450d02342c3368def0d862dd45c283d9078e0bb44b391b504a5) (ReplayFast.packedGroup 6 0x19046a443ad86820eb46034523898a194c1bb852312891cde543885d14dd10b62168c5f0f1e2f7a388cad31c4d011e1b280468daf15844ea462f8e8638342c645af8cda43d2164c2c9152511ae040851912ae05dc05b8bd280e703ac03982fa85c71fe454b40738d2601cc32f82e314390b661a2846a80e7197c1cf807305b2393c68842d999fe168c34d8dfb15d609c45a188ec80e7197c31785af0f4e0b640398ad88b5f18bc2d7865f0dae0a2c0da82e922391b5e32f8d110da30434682464d8a263032311c01b081d177e16886d089ab0a0c42f41ad8aba06b2229c4530e6d130e3af8d5e870f09541c344098c8a1b5a165c4e51c090a2626a8c2284a706d44ef41c785121f4a075c0eb1f4e23ca075c2530cbe03ac7d08d0a81d7197c685807d1a2203ac77e906306c2074431f885f0ff903ae479807d1a2203ac20486470cbe172c1658efd03a2130c2a082ef0f6a062c0e344c38cda203c540866d101e3bf411182a30ac20744274928905de3c1455487e7223645440168221153245ec0de86670bbd0b2e2e580eb09860b2c26bc3390a810b2e03e8d11098619b416584af0e9e1342165c65f08120bbc1b483571a2201f42d18bb51bd219b4323844f08aa03d416544c381d60a1420485a30cbe2a0432f869b1a0a24d43178b8515d606c43268c8085c309fc26140eb81d6094e20482e081d723cc12980eb0c4639dc26842538cbe342c0758d110c4601f420485a30cbe39dc3e684e708a2143c4678711123e2f2c12980e081d7197c68580eb0c46197c73b84d71aa51fe602084ce81d701f43118d110812168c07587cd8f9a1fd634d8b448f9b197c34d8e091a0a387c5c28b75019619342a983c70fea199457587ef063e1f3455f42538a1e052412947b585de1ed23f3c31f105e1f9a39dc5e70945188e204865f143a10242d1873b0cbe341470f862318c11fce0e682cc867318f419c8ff08f6b18f431b8a148e9f113c7c484548e233a5c467891f065e2732299c533119106b614081ac8d4b400c80781ef1d15188e0688623195e1992299cbf3139914965f585bd06ee3f72270c22b1f55133e1108e2689871f0418144938c7e155c2ac8b4a88eb2b7c7e242e38cbe0434171897288ab0da41ab84ce8813197c1cf43af8d2e26b21cfc10d0d010e5695a829e821b01cc402810c8323205c1dd8568821b01cc5f1810d00e609dc14f87f90cda192c1ca8d0b1c5a173c5ff851302ce05b411088fb03222eea1cac10d00e609dc14f80c90ff219b43258d0b11ba1154261892d073e18f49268cbd09260e54452874f12e20ebc7048b7f08122bb21cac3950a6631845bf8aed169e33ac31683c712e2077c8af4395872a31842238b7e873f192c0868d0b11ba01cc13b829f0cda1fe4261892d073e235c23a439f9a16130c039890f073d130e08684c300e511560398d0b021a237413b829f01921fe427084550a9a168c39d869b05f631841f78b4488ab192c336807304ee190c221810d1a162374270829f01921fe42d1869b05f6115438844e180e6342c08684c384ee0a7c06c80d3097f1ff483144bd897e25c223ac073021a09dc3fc829f01b21ed21cfc073021a09dc3fc84e5053e0364069866d0c96310c48884e0872b2bb4675871083f318bc4b841458ad210ec40b410d821a243c039410d8c9619b40398ac3021a09dc5f181f9063e204c0c282cd039a2ccc3f3821b132e02dc0128045007a139408983bd0a4904366858ac3072a1b6c08681178d860742086c0731a161fcc1ca8ac300e6342c13b866d0c96045c0a282f5162e045c6858ac3072a051471684e50db6494c66b88f50c02320c086414580e609dc2e78933198a389a08bcac3072a1b6c0398d0b04ee19b43258219028a17341cf843724a62cfc58b80450082045a1cfc4e51586335c404414595860e5436d8219028a2b0c272866d0c962cfc01e8808828b342c2e583951586220c6e0851b07ae152c022814501c50e56685866d1a5a01cc68587f31586192c3368d0b072a0744937847308ee295495a839e872b01cc13b8ac31a16192c3368d3b166e11d44658395097a39dc4e284c30d49232e0398ac31a1609dc6a48475059e192c3368d3b166e253c465447581be19b43258e2d0b9e389c23a886a9197232c4e2caed03322bd450188e512e22f6c5bf81b3025a41e24a7c64b0cda01cc13b80df01ae370423a894e932f174c2aa89f30a81253e3fe8642922b098c3ad46a58b461a92465c9350d360bec72d8a1312cd217e19180f3059920261318113033227d495f8c7b215e430c11290cc8a4b14942b448059a161fce19185768f6b138402d8c3489c30184270478586461fcc16644bd9336268c25e89b28e9719b446547298cda1e12108c511042112fe25f8ba68e2331847048fc715d913862b4807909c2149235bc279259919865a78ba3078e2dfa039c72900e50a4613983450d6d01ce03982910cc2144c6ab4661852201cc22b86610e221d2c272811305da01f45058b95140625c40d9911a8e970a4403980dd0e951c4603e87108cc301cc14882ed14be01f438884570cc11c4603982ed14be0a442898dc108ae2012299c7b518dd102648a8b18875f2bfc5908b0116222c741d78b248523342c361807300fa342c46e829105da297c647429180e60bb46858a5f11ba01f46e086c316ba))) (q (q (ReplayFast.packedGroup 6 0x122c8a588f302a2068422b80e700ae1da465a921b229a13b44b240e7a11a451c0949149008a11f4073827921ee00cc4db913a825342348a3802900ca454c024832b0f1245343b592b90d8a182c95e80752276091c12a8223227e455c09482668343452c0288db51b6e06848a48cb506520de43b986c103b620820d0c63f08fa27ca009c63f00a2064c08c91511302043c802872b016a02840248db51b6e01040c58185211a068490f8013010a395c436847d09b22ff465a8ae0802723cc8a5848b00ce451c0208db51b6e05340b8801103520094193801306f24ae495e8247227e2a7411987a080270e0c3b49329196900468a5806722761b3c3be860b125e004c00892b90e3e1c9c1bc82230ed21d3465a41a1830a4234033818b228e01048a980b5054609fc1408277176a03dc07080e7064e0534326847d03ae44ec3678133229623cc65a86ae82670bcc03381a105e6019c099831b0de614aa0ebd1470432088c119913f03c2075c4b2851f12c510c61f384310eed105e20b88209303063439549758926418a4b8c6450fe1209e0a08279250a209a49ccbd10959223e2f9848e8f93223c06589388ca3110c28583e88a8318dc93e41c98ba6191c04081c921ea18dc70c854086b701f45d141c986b6072432390f51ad602421adc5190ba619446d19203030235ac1ee8052839307243e4835b088123169468d368b6715ac184c6d30611152646280d115890cae19583e50b66152403b49518c7a18fc063494f88fa2f4a4a1c5cf04751ed660d87b518d1105620a8943072e0e3c75f4943a1ca0ea475d48f189d614ea2dacda90b4f16d44a185a711e227824a4c4f90a75250e4de85a71441008600e86710cda017c4a18525003a00840118e17154e0f424a1c01d00be19b433892770b7a0a3249dc5c123ee022c5e1492985ca022a492c6e90219241e0658bb68fe734240e882e08f1719043f94415931a3b121f0c3e1082a0cac3c548fda49a002415b845e848b09140ec8d9c91c7496430e88b0919705ec0bb80b70fbd1b5e36b92b3148a06c44fd48978cf609ac120489183aa4572446c8df032a2e123b6c8e3032a2e22304c60912dd1d760218a968e2f22ec7f846d5988e2b440e089aa87e70fcc3ae8c2e820f041c0858ec483cf079c1c483a31d751b2e5c28697173d14961928052898f028c1228c6a87e71d745e643f18f4603e218ac3f107e5037e32583310e2d022e04580df0ce219b431b832500a6163418a809081bf037c04582ab88be0a7a13eca3112e501b6491879900d908de91692cc81bf0a64045893b09c6331c06f8d50843f25844b4895f12da13bc4b241e7a1be0e5c75c408b811618ec5a986710cda0c94146852507a1022e17681e71286022c9128d2901ba203c28b80868117018c4a182ed03ce022c248843a8407184c92a408b9276250c36a81e70116192c101881708f211c45e791b5043e173464d421f902e01540cc864b0d9632ec07c821f10de23ec48f819910ea24a444a8597112d087e40b8cbb0d96087c41889ae843f0c9407c8199029614ec48f88cb118223f415588908407308440b41e7911a022c10f8a6525120bb449281e7120e0a7c13e876d01f2131c1018439056a2f7411b8d371312251679780fd20e908de11b8178898f4a24483829f0eda079c1328d37249e138c263898908723cbc83a80fd17b924969448569120e0a7c3b68a8312b9241e325829901ba1a22446c08b0daa087c944888d120d0dc600c8370920f079c458819914f221d2446c2ed1842493a36ac08b03e715a495541e783e616dc0f385b118cd13fe1a189ce83e7079c0f989c2843f022c45885690882035e03188168117035c045893b1382087c27142ab80ae3b3c43a421f94e60d8c21d890681af022c94480d7111a30746bb8b0d04ca3df491b81d301f2124c69b85f10bba0154192821f09fe1b546008fdd17d628c41bb895122d20aac83645dd8c961772446c08b12762704539808b12762704132888d09c513fe19282650be213fc2de8925224245f4112918c911b4a24325836308e222340cc91b51a6e4afc4ae89891a691b5634a86d49287138c49d408b81161032483c263120d223625984388117035c5338cd70c96152c2a3905f1f42174c31e8265236a34dc21c85f10116205c27f89ef111a260456389749277493c17640d785da035c92749338c7e48ba3ccc94b01de258a312ccd72512103206bc62509c6103406b87988c4b0bb453c864b09c638dc312836908fa190c3fe886f018d24c67fa8ebf01fa40e2469c8d3032a2cc2494c19900ae21d44a485a503be27f4764491f994e224c1c88d5c920303c486e404781b6011a479d14b0842454a46bd2210219148e59d8b6117162e745b885231755135e1ae84d691272404843890116063f82448c8910a3e224a2d7c6450b5d233e235875091972fa464648ab845245ca42fcdd70671217628e88ab137520be0e88bbb24990ebe1d789be9013178c63844bd8b3612f413288058be22012306c60d073e1fe2402c76123311f9e4e9859918f916462c887e68ff3183450e42dd92ca0b7452042538ff2094c49847f9836606e44a147d3927624a40d989d88f9b259c16e8a428f6b0014639822b20111e9e34e837c8d2b1a7434a89b48f1f04b453f42f7825a0bda3afcbf30ebd1d3e3e983da8e87) (ReplayFast.packedGroup 6 0x9aa179c597075909563fa8b4e845b02fc179420d8aba2cb2105cac909e9082615b847482af032c0ab41538b82022c52f409d92822b5a038c4d5189901be1e3812d114e1cfc39c87410d92494497086cd242a13cc3f5815b0c4e112c226820b041a01c403785c3084a1aa201bc1b90aa209c410487ff146a1c1c39f8739006e090c36492e10dde08b42e285c90ef202740a983e504aa107c96443c3983e327c72943a184b225ca04fc09f033106ee08685f1051612f43b08805044644e479a9171048a199c0dd4205840a1ffa1ccc259036208147174387819e0fba1a4ca790bf10d1e1928564815f40740578fd286731ba404582e685a7431c3348f7e854f1bfc459426fa1d243841c58ec48263137c0988b7f09be1a0413782a709be043468282d31cee385457642d389be043417784df17b6066430690ac854f114465e426f89be342a098c4df1a1609bc09882a6856341947e5413189be1a0426f86c3173a19b409883c309d613643248e090aa62dc4224851f0cb21ebc136910e84df137c1378e08854f137c5c5426f89b2137c257833917ea309c1e38449054e09bc56b839f150e1a0415885d90bde29742e18c5b0a3a1b2432c8d730bd209c458a42b1a4b215cc185831f0a3a2c5425c827114f61eb448686fd0b42394c50d426f8a7e318c086826f150d0a9e26f854d0aa20a9c629426f84de0b4c32e8449078e1c343d787e30bb214743a382b10ae90ce626c84df16e21a5c26f8339149a04345d543398d2e0d1c27584df0cc22eac472920d0b420ce46d087a914062e5457a86c91b310d1e28f84490d2e137c06585930c1a2eac55d86df1c9e2bd219cc5cb09ad0a7626f82ed05390cae0d483dc86371ba40ea82bb1b350c1e18e807c85eb0bd420e842523d90bd68f4841f23f50bce15c80f8858f3a7475d42c19f0e3e0424b8f58856b07ac0fb81d121f50a6e48c8905078e23ba133c6710569038e17480e28433251c4df8a2303622a420d4c5110b9a06a410c866f056a00c41e983a104ce19f2134c45319bd099e31a830683af0bbc16341a98a22173410c81a90cde140433e864b006106a60eb82190a2217341e98267043606a41e242678cde24245f042198b9a1444337867d0a2218cc49041d783ae1734288866f0cfa18d41e240e381c600420ebc1d70a2219bc2e689090a09075e17a80308343144c4008a92832f21b41b18338829f4924465413b808202dc0b280e0826b22b41f781f70c5904ce47f837711d104a66d188b0824f1b0c51541118d860752071c0e3173904266d585a68203043417340e7a49a34da05dcb9d161202ea071d1b90e6102ee7ef919e816306244a8802481571c64345872c813330f429d407587f610ea01ac4eb243500be1348736804f2dac2cc8b68802714f42df4011805e3b840098011216a05fc0844013802242d40cc8027229e01d4220802f1dc2455400983972295004e03a814d0156455c8aa85fb006a3e440178ee1013201240328011216a15ec0c09147070e004a055c0351f2200bc77080290132009c8a787c5227e10ec20b83df0f5501d601a8f91005e3b840148027229e004485a8383076202ac2fd80750c26060489f81e1228e091c219822b21ed01d68a4914b22aa0e0c0a680351f2200bc77080290132455c1cc876b0ee61b143608075082e088c131913e81570e0c0a680351f2200bc77080ab082e09ac89f40ab806a3e440178ee100520264013914f0d761b1403b83df087d00be013914f0f8e00ba04fc4e90a2e1222017c02f22a2004485a8101016100d69468ee1002242d40bf904701fa1ecc8024027802242d40cc8027002242d40b59005006a3b8407e80b0806b4a34013cf91002242d40be908d0306454c8a58127084e1da40559047092e04448a6802722923b8408480fd200a11f40228181228e00d4025809f00ca36d46db915501ce02ec0b6861104d502ee07188830176003a093c027026a4522088c3e30799039e8ab857b0bfa0e1a055c01102fe42d201ac035029a3e440139149026a3b84014913f22aa07841d480ab0d761b1404b90f6806b00440cc90b4804f009c1c1839d00c63b82013cf9121ee45542b1914b07ce00d400890b506520d243b181832542454c0138497016305fc823403b8dca0492009c18322a500460088ee10026411c07d802e80270614009402fa56a4012009c0111dc2004c802811122a21e8c1e49149211a4014058814f00ce06348a9806307060edc8a79155229623cc0548545009e10c47c8803b005e03e40c58743228e1c2c3be913f2276286487b84fd0276158c2b783f2805f053c24580270ede1a0c0cb401380224ad47704011802601440c9811922a226048a9810f200a1cac05a80a12296039c8468011024e118c23e8dd1229232d40178329053603845f980411f2205441958347229a0f7c1ea412785360392008c29b0316053405a80a1129e004416380f88023014465a9149228e4234479914b009236d46db848b094204a47c8801115a6002a073c05103260614395401380a2064c08c91511302043c802872b016a004c7c881a105460b0413f828104ee075c8a588f301ce061484640e781420544093914722a60124073822122761b3c09941d7816a253c65841a180263e440288193023245444c09153021e401439580b50142062c0c2921f211a)) (q (ReplayFast.packedGroup 6 0x21441e48a67035d0366126806d002e25bc0d2810d124a048410783e3059e235c257866d0556036469083d50aaa0b9469b81bf16be0d343c8874516de2ae41598af2849b01b400b896f021a069449283e311ae09bc3b682d304990366036810d034a24941f1801711ae0aac090820f095e19b406c828516be1a441a687970f221b249708d4711022ae45008af304e60f0a06cc2ab01a6036414c810d00da192c2d786910e9612d4915882716be2dbc5a68b9315722e841488af284df075415586db039d093622e81e4835f2e6c5c98ab91bf2280200bc69d002d04860d7812111ae01b43128d1d1f62417c2a3826503aa10e469b8493036d06be031812100da11040c84121821a069446b8925011604840ea83c907c601b4325866d035e0cc414f8ff70d1217446bb8de503320fec0db888f1a361db425185db111906de0cc82b4835f235c492808b14f214e46be4121821a0f8c325866d08be156c0908f670d46484a090c7330555005e0869221021a005c0ea826f034a01b45c48b8312ce2ac45c282c105ae070400883e316ae04842b4820f16ce29e4840412180ae0d0c7f6401784de0694257810d002e24941f18b57021a2e1c4b38ab105ae01b45c48b830b560aac06482990bda1ef42b4820f16ce03bc222904f208a208c0ee86e50241005e08686e9245a06fc086896715620b5c0368b89170616ac42684af07c62d5c15580c9053217b45c385510f7a15a41078b6701de19742228b1f208a415453a88230f2e1e440db81b3035e0cf437287470f3e1b242f2811f02420ab424e827304ea028412685a9002d09be0d284af021a19b446b896715620b5c13786e90aaa0f8c5ab8395037e073c7d882ab0d461b6c1a6820f1a421e445b38aeb0e8a0ace077865d05650e5668c826f91ae0e5403681d51712259c5588b850b3e070413791451ede27e21cac06d07aa235c1ca43d5a4fe09921cac1a500da07545c2826512ce2e2468e83c9170e176c44742e587924ad420642d380da09aa160c59f0b56313a137c8c51bfd087e1358d36834b493c086414582e606240d2406d8d86043449282e503aa01b410f8395028a2454044421f872a051493d928d072a0514325866d043e19f404484011935087e086924f124a29e41f18395043e05142e6826305a501b6086892505ca075492783e3028a0e5410f866d058247fc036836b14f2098c137806305a70dac0cc8d37257e181c1d9426f843e15a40a28cd71a6e09ba036c10d041e2774086892505ca07540a28199072a087c10e826300da079414e83d5038907960f282d3216607c485e42d383be076486841e5a15642a40f290b080db04341ca821d124a0b9453c806c858305140868925249e0f8c1ca83e50582245428d42c18cf60e540868145124a493c1f1877104360b940ea82c11936043453c8395249e1f1c1018d370f6a248a160c21f021a0e54288814504360f9449282e5041e29e40ea924f07c60664257864b0cda032414c92b5110624b42af83bb0c86080c96584f712464afc16081c505a62d044d08991133a158c31643e5821a2494172821f0ad219ec0ea8145072a098c0318bad0c3e34dc1fd826e87c70b9493684db01150e56086924f028a192c33685cf179e27741ca823f152e23ec2378770872b0434361866d179e493c10f81450c960e5423d80410ee2220c2af8e56872b0514086866d179e2494172821f0d86320c9468a7908ba04441ca8d1b10ea0f564c1859911190e5643a92bf07660e547f18eaf01fa40aa1cac56312d1087e10f85cb0cda2f3c83185590a96051464189dd152d087e131821e856b257495f8414853b160c44f421f821a249417285cb0a96493c30f83b10116418c31e815394f214e4256414592ea087c086892505ca19ec9278153028a0e5415a88dd2492249414c817882a70a740a94145856a098c1f28d3711ba043433683d501be0f8c107814487c70a7c06488dd0cda043406f9001249e12bc49282e512520f8c28e91850ae50f96086892505ca04421f1c9690f32257c4b1894b12c20d1423443d5924a0a6433d88c6843f043449282e50222493c10f83d52596187a1eac2b504c5087e08692030cda2374325867d0a2e087a15ac8dd124a0434325866d0b9e2f3c3dc920312ea0ad414c8171125a2ffc65f8203256a043432589dd11ea23ec011922b041e353215ac10d0b9e25d4336892505ca0444361920311ba1ee402a829f24aa09ec4db85d9152e29e411d845d251a080c1ea8383041e087c43a83d90bf6197c68d8c0f07c615143908b5707ca0f9c3c6870507de0f1c27782b50b762b540e08ee887df31442cc8c5687cf2fc42cc8bee87cb30dc2cc8c3887c72e3c2cc8b4917322de42778b5a87ab11742b4836b10ea0f541d98d1b0c0d0f5660783a90736322c74242c1858240bc11390bf218a125c81643b3a0663ae407e8fee861303440da829707660c243a043d38d3a2d5a1e6c7c9019a033c444433992de1a5c19c83cd07a618344b989611c9e34bc4a943d3a44224da1e6c96f0672122c1e684e30dd2172c1738c1d1f420ec464d43cd92de0ce495f888b095e1ba4167896109161e641e643398916137c19c85cb07a6152a137c199257e079e0f3826e87a71a5c4b98fa70b96418c2ac81d106d23ddc26a8024879b328c066878086570cac1eb43ad8c2a) (q (ReplayFast.packedGroup 6 0x206000806b00ca0034672864521e90036046800d00020204032806919aa059407b823c82cb01a4032891b030a3d747cd8cd502ca206c24b884881ef48941354081810200346604095940e16f2046c081001a0004033806500d206246678cc11ed502064b8800d07b2000409c8cce80f70bfc33e400d8c8a003400b80f6801b19bc2898128800319140ce801701ee00040ce801700f61c8c040806700d601a400687b9046a0f64849400d908e212c033806b0fc220a43d686fd0e4a20e2000c19d00f60204111808d001a000404a806700d601a440988d107b2424c11981a1211649fc84c8561241e423c0ec81bd0e06096a0d0c07b033a23440d08d470e460204033806b00d20f6484982350f722114425884709de214a0d0c2f10cfe0204111808d00ce01ac03485fb03420f64849823321320c843ab909c833f21fc43c419d90fe213a0b2c1850c8a35f43a7407b82c205940b4807b010219140ce8da30cfa08d40cf81bb05fe0a84494845707b106ee0358069218201ac034900b1a0220920cfc23500d601a40c282ff081e067c80590c101f6414a0cfd1e1065e2a820cec7231b0e19c40be82210e4606140348d270e3606246ee415585fe496a07bc2ff049d03d613c823680db01b452140f18ce21492059c155053623a4477890d085246ca04fc697244d01fe6078930803b136c9118017003a0b9a01cc01d0072136c00b8e508073007403e8039178a2f6c0cc801d05da183400b844f243a41fc04f807f1fd60ee45ea83d921ae0a6c06580b280ff006c347804101e201fc5ea88f481e3175412f40b38f1e28da04fc649243a2f6c0cc801d05da183400b868f167a027c28a875f0e52240432485150e521a3c1ee84412475027e5ed819905da18341ec90d71762018469287e880ff10e421690d880e728741748b9d19a6263c531826f1581017e33d84ce80970094721928480731684685401d8d1e2c9c17280f5164e00e4306844f003a3fc44548d9f013e01cc5ed8b9524ca434c86e85632159007600e807f00722c9c306844f0c92012c33a85150a2e11e44e4819900e622745ed803f24ca017686d8b3b21ba0eac75a404b80722c9c306864900ba0904680804b0cf9017607a860d0c92017c68083a70cfa0f2c02e82bb00a5017e00e86490cfa08fc338862e809749941e5401d803a39b401c80f5164e012a00ec03901ea2c9c227805f090e19d4570843b0039017e01c80f5164e01fc02f804b8b2a012a02fc64915b6202a025c44f0cea092c9448486803b03d403f864910162b6c03f880b007203d422786491fe2121c40b867b00be00740ed4039889e192401c8673009649bc05981d08097012c059c0b300722c9c2e78a2c816700e42ea85cf01ea113c03f86730c92272421c8a9519ae0642025c0390b9e175407a804b0ad210e466b819108fa0e92025c0f500722c9c2ea85cf0096183466b82ef087a207c19e404b81e20a8c00b8cd70be201cc0dd8761075a130446640398072006c02092ad01ee012a01cc0f700fe00e440586491a8a3592025c44f0c923514254403981ee017c13482a3091619c418b83cf062200e4025827700460c9c54b87a50e460b1467c80b30db217840ce819f06324ac41c042778cde25ec1ee818f00a509a6227847d0951097e28a8a6881eb15042e9825f01ea11542a5425f80fe15044058d651a3a11e41a541db8abe006c388407f80fe076c499407f80fe076c141828104fe09dc134825f09b23b8c3dd834d01c109a603f81db05060a0413f8277089e136c1a68d031151097e03f82690c76018c12f827705dd09a613f828303b609dc299814b05ae0a04227807304d2121c0708bf305c601041ed85cf0b7210e421690ef2402429c7e18151053509a6306827704fe076c299807305820b5c140867b152e3404169407f83b60b5c141828104fe09dc227807f1b3e0384559899e84bf203c3068439103e15a430683950679076e31d864904be173c23f82d7089e2acc0ed851702e9076e1f382810506076c01283530109097e16a8d0a83b7097c22783e705020a0c01284a905720b0c1f28269069e10e43068063071a076c4ae43e5850209fc47a4269889e1454134425f88f20f9c26c84db05ae11f40bd82810506385c13f844f0d422a5c47a85d504be01cc1f243e785ae0a0c140827f089e01fc022835f00861d741a688f50cf6136c12f817b106201cc35083e5885a224c48e407f8baa01fc54b43958bea3de21a6c44f179619ec28b875d05c622a219ec0f10be22c3a16bc2d70b9e2c9c68542e58b9e342a16bc63b0f72066216ac44f09b6279433542d385de2f6c5eb42c19782296457d8bc7120e23a2129c253143d0a4e4c185ab0ed9041e51c810705250ad63af83dc8567075424742ad9cfe077c73e42aba0de08b432142939d46046481e4291832a2eba144c1b5068a0a4c39f87410d4e16ca13ac69d189d09be0e082d10021097e1fe8438849b1a5c52141af8d2e2d5a0d2c0cf1b2d04860108d82821b338c12a40d981b21ac425784d105aa0d7434c8b351222097a06cc28900fa168c3498bb9002e39a43068e4f096209c447681b5133501b64538aea802f01b408688d70242083c53c801712de093406c81d5034a30745c98b6f15722e6c2cc8adc834b235c06c81d5049a01b400b896f034a249416782651a6e) (ReplayFast.packedGroup 6 0x49243e3928900e503ae03e8072816739dc07580b3033a10ec0cf8d5309ce335c1d240eb81d6036c06a84be81d711742e5819d1bee0512059c5cb24b6067c22e81a90c1a06742e58f7707ae10ec04480eb10de02ca0d4c017033e0bba0d0c07f10ea10541d4838f1d3a3a1a0cfc5cb24da06741318bac833b19b469640d980f6019a01bc6930d362e34487869b0b4618345b3864f01b21992000c001006d01be000806e8157000405540078002001a0cdc001107905ee000852882d30004380416580024af20adc5f51bbd055e5d483a1140905562fa858882a348841cf411d94a21fb208dc345036a183414486290c5615ac67382d880d301a45ce40f98a86391a074cb971d8e2d8a065cb810d2e2dd203ac01714821ba4167867f0126046c2cb80f900ea005c3e980e90f7e1bec3ff8ae9050a0a5c06588d882372de407cc6e9011a19b432285770bde33dc94140e99876311450b8afd135101d607c85af11b203e403a808d0b9e19b43228d59011a03e4074866d092103a603a808d01f216bc36180170cda158432280e9180a302a074c67f011a21bc22e86c301262d5408d867f09fe024a03ac67f011a03e42d7886f08ba173c049801700ea047446c80e91a620d0c5aa40e9802e173c2d7811d01d2102c1018240823b0ad408e40758cfe023407c85af10de11740498383002e19b42b08da31a5a01d41b888152512247c46c411b8b2e2de207cc0f90cfe023404980170a5e054437482dd05ce055472781b502361efc37d87ff15d105565388a4314fa0bcc52d4151933226944c382f3134d03e633f890f01f104be4358bbb0441046e737811b06822fb208dca111cde311207ccb8101ef005c85d40c19e46335c80f408d811a2df205fc3ed0e25024e5c08663012502760da8c0281272cbc5bf8017148249b45aa86e9059e083c5b284651a5e2abc7278ae8811f172c0d540719a120744038408d8d3a2dd2041c0cf185502062e68d6100c6092a03bc2270456442200cc223011a055403b819b01ee108428e841d0032088c04080830236023c0018093030a0afc57182ab094223f2049c0930b1a0d22049c51d0842107404e8018811f33846e982271bd9020e920821d0436372c01183dd07ae06a42c685f28103088c8c3811b09c2446200cd1a7231e020400c80ad017e030405e90a31c7a000c1118643248245fc1138fb30e9a020c0c591cf029a471409791eb0de24b943e840818006463c71e822303164714049815101020614116817f01f2428c87182a3057e458c0f1810f011e406c8bf9241224e190c115922b1f6618042844081a31e088c0ab808122fd055e25080031c7a4a1a0a8c0031c7a088c0a884a117fa02048bf9241247a20ac17641518316471471e8003030a08b40bf80f92146438c15182bf22c6078c087808f203645fc2398e4a8127008c1118081043645fa040c225224d01de046815500ee088c28e842508420bd408d8fb92306089c04040778a3a109421082f504c2088c03b8e2907ae1f6421b815680ef147421082f5044638a422084250842046c7dc802901260e0c6e5916923fa07ac02c86bb0d8a0f5c1ef807702fe43ac0a8818521490556210842520da14743ac808d0842088c0aa819b20ad02362108419011a41a20acc3830d8d0236210841923de088c00184210832109428e91a923ea1f0c720808d030a2b8c0ad84a114c202fc0bf90e5250e46040b28bfd25460a645ec815882cb0bb48d4415b9c82000c155408d857e0af4046818515c616320accfb5045244a20abd1d7225e47f42a5899482ab088c08d904304563d8a07bc421083a479c8c880f71f6e08ac89540f78446046a04ec18515c502362b785f88103098c8c9407b973a1b5404e851f00d101ae8ad829680d32b2c53b826f1345019e8df857f2359019600b87f8803b005c173400f8b3233ba006c40724ba05ec05b894e8003213c34d807b0002032c414801703390006427800d108e203403d8001103a215c033806500d2056c37b86f90dce090c007823103da49b41488842801f000440e806500d208ba006c07b10ae019c03280cd02b61bdc3ca8ca3109200341078842801b01ec0338065019a056c37a92e100d21bdc3ca806b24a21f84425884f0992119c31582f9107211b419f869d108a06a442a40018002200c006884b033a215c007801d00ce019442788490a3e11240ca8158801f067400b8829001a01ec423884b00ce01ac0328a32801b00340cf800f002e20a2007c06700ca0a2c03d800f02aa211c3fb80d10dee1cf461f82d11019003e006819f001e20e414582ff10ae19146b78835102613e46b9407b8002200a007c00d0002019c427880310b2005c41487250ea61b340ab400d8cfe0672000c85700020a140ce80010c8a019c034866d002e0034437807b0ade087448d90970646071c0c0907d001e046c55283dd212a11442a28b57148620dc232886880f721bc006800100ce01a410e891b031e0cd49468ea70cda191403d82630aee4934428880c80f7019c03482652122207442a82591019003600b866d0c8a003403d800100ce01ac034821d212501ee0b4807a801b333c1968187199d00060408001001a333c0c2808d00d601947de80f7095613740be843b1f063eec2a2884e81ef0004032806b001a333c0c28f65011a3ef442484971f65))))) (q (q (q (ReplayFast.packedGroup 6 0x54a003c42103fa001c7078789138e1f42003c4210146091c0034019814601247158e491c261f4412392e504ba00640b2402b8c661294015804f029619143248993005e363c0fe8da88057044c0e381bb086e0e0c02780490bf6052c32386490c9639846f98e1d1c8a028c123842102d21ae41de8e63042607f402c8007015600ac24b8d7f17a605fc6784113809e062c0c081131a72040c6bf41138c66129408940a7809e06ec0538e311c0e05ec6b6814b1bc601242fd8e0b1c0207f4210818b015637f20bdc17f014f36cc08986450c9238c4165404f8c66013c0538cb7094e044a053c6450c9213946d9804f9972052c64e81c70c8a19240e48cb709ca122c656804f084213a41c183b119521e240c58773194a091c0bd80a702fe32420e4c14b193a191432486770c96045464480b517b232141208c9504562292089c6450c92044a0cdc14b033605941238db0838f06ec0a58c28837734ac0dd41bd8b4615fc5ce41bb9c623284705814b1bc607f430441a98c8e192c6d48dab029100be32386450c92192c017899313b606d443e8c2c833b19143258a1d1a56168c70541718c8e19145fb41538ee605ea03ec07d1611052e4eb826a8293191c322864b0b69036606c85e70bb631d2071cc6506b2319a06cc80918d9008607880210121031e6a981f300a62ce205dc1990946005c45c80e514923f8c0da896c806f197c70480bb00fa00dc3f787b70b46197c00b8c3b1a0a1a6c5a140bb85f6197c68580ff00f902de2a7855318dd023e4a2902680e322d40d4405d83422572029c05d00a6098a037cf2120d6040c873405f974a2adc1878af080bb01cc2e586191f4e17e2029c05d016e49f42aa808f183a1ba4173805301c62b3403885f880bb49f42aa808f183a014c37482e7016e038c56680bb00e2017c1678d0903a201bc0638d4100ba291a063c85d1c7e049c57b8d2f16e5023e05d927d0c6e493c37480b7011e18f406c9253018e014c27189f705cd036693e86370176017c28d85d30b7d02ee05b80d924da02ec21d40b7816e355403440d9a4fa18dc2e9808f0a9603640a4823f1906321a0a4c5d30a9634240e48cd90eba373206cc5d30a96023c92983611c4e49f492785d30a960ed431b820f1a1215540e8806f0bf6307402988f5130a12140de405fa4fa18dc2e9864705b6321c108925b016e34242e9854b0eba017a037c5d30ae201bc05b85d3011e03640a489750a961f7465541498dd201bc05b82cf249e12bc08b833b1f41038e2ab8d090ba600943ae854a81b301bc05b808f0c6e494c06380532176171c5668366818f174c2a58bcf080a32aa05bc5d30c8e2a4c93e863d0c7e1554034801712ea29cc2a583c5008a2ca405b819d07f60fe2037cd5500d2174c6b38b2716ce35543068aeb1486052431b8cd900a602ec06c80c701922e1c5ba8b4511b6213403740c78ba6355402980bb01b218dc66c863f0c7a49b43068a43164e3424071856f10de062c0638dd71f4105265938d551486183402e926d0ba634240e88dd5249e48bc23c8da30006092c93882a881c7038c6ea855503a201740a487dd1f4105260cc81bb06ee357447540e38dba262c0a580c51ece376206cca8b0ff502ee2a08490816f2f84665850c816301a417480b100fa28740298d091f4e49f45ce81d30c7a155c00880b70ade061c5f080d8816f0c9405d40b1943a014c0348d090ba602c405b83251146054a05bc2e903a601f42b780ba81633054029c0691a12174c51280b7031a063c058853519b6014c0718a1d029201f458482e9039e00448cf8d670bf22e742be91a0829315c40eb855503a1038e92786e9093e0b9c7b392ba816301a405b853b0cde038c0588e3a81c71a0405bc0691b8202c60c68d090ba649f42a58a970aae1d746418171016101a60348a25078901a6034927d0c7a18fc49c40698ba615c407181c70ce2191c2aa863d0c7e01a492681d9060631340a482e1016e02f40d58e7724a6067450e81ff05d2216c1528549202501a631f80e30aaa155c31e81ab0ce2191c92681d900d21fcc85d41d985c201f2034cd090ba601a42a5833b06d2148a034cb9d143a476410b82cd03fe0ba403489d11199071e31f80e3060606ac09e8c4d10be242a0dec33912c506ee4ae868711a634ca071c555035617e42e987d7063a0c1c3fc90bb01c506ae93e863f12f106a652187ff15d5021611d822100360214120405d96d62bbc5c281ab03522ad434b8593173e237c2d0805c83572e1434b80ff173d06a6697812680e3168403885c6833f183473a8200833b19c428d8da2824f049c1e98b5e824f28ac09380f718c1049e4b0812716b203fc51541279456005c51e81b50c1a049c5ad819d0b3225820cec19d1556049c5ad854f1456159c00b87bf120628f20cecc610c1a2d5c0938b5b2442258451e800f0f7e1bec3ff8ae50c3609fc0938591063e204c10487c080e703fc03e801705ce1ba403986c3173a1fe40088b0503822aea034c2e900d1045e5ab8a4315d6033c18940ff8b9601cc7088784816724d450140738b960dd408b405d8166113c593805d0ef6172c765405d9cee02cc00b890f00fa01cc22782fd11520ba450e928903322f6c02e4073802e02cc48782e900fa0674336844f0c8e1b0c8da8e77151601cc53c843b04c603fc0f08ce880e7) (ReplayFast.packedGroup 6 0x39fc7408e83013639e2052c10f01f63a547498e8d01363a62026c249076601347f980fd206d0276151809d257e0f341248fe71fca01fc7f180a5005a1d9204ec60d1a362efc251888d013a260a03dc817018d00e61318039002203e4101866d101e117401f860d0d86005c1918a790ade147401b924f24da031c031881708fa068201bc019054a2bb470480b703ae01ec01b82771a0a09c40968a0d0452096a03dc27714123412034c011064603e2033c875126e291c2cc8a4480cb16644b3403f8022093c07c40118642371c084806903560b240088241007e11e40c8403f80d204242e7861717aa393c19085d903561b0c01f4011821201a42e7861717aa393c19085d903561b0c008803f92f22a6c00e826d03121ba41828e09040e082a008c0690d862f5472781d500ca005c3368da1217634b4152810107b21f2c00880eb00f600fc944834f1832019a084c255002e01cc3fc8e4f0d86074c07b81090202446488e81bd00210976011801b1dea1a7a12aca9b0642008c00d81891cbd09061df819b874a031a034c6c3002e2f54190825d00d20904265819b1b4204e4136827f060a496410385d901ee3824105c2a515da02dc10582890a063f02120c25d0b9e19b412087670876080c164850f003219b42e787670642005c0348bd50c3215bc2ec86c30a3a49b41528e09016e095452e802684830c8412e82c90b9e49642b786130a6e146c200824084bb0c8472642499d623a3c7598ea518123ada07cc017217603e20f9c0530d86005c33681f3129e0eea113c1b90ffe1cfc39c86c925c209c41e140f980e6005c57680f915da1b0c15282270e7e1a9c0eb894c844f005c6828aed049218342ef82268493097403287fe844f1ffc12f41ffa2123e2c113911083f31a0400b8d0504ee09c433682f71ca6388c05981690161075e2cc81f881f334140da81f88163095434080171a1616840eb8c610032111c70480f903fe0924576832301610926340801705be3184682827704e20954211826e81f31a0468585a118c2075c00c8447002e341413b827104aa382414d86c3054a154c15580b104922bb4403865b05221dfc07c87ae855738240eb8019088e0c8c0ff42a98852031a09fc13f003108ce3018018806f00dc11941ff806e07fa05bc037016d01ee01b807a826300dc0984133806e04ca152c03717390a8601b87e6853700dc3304291806e33aa144c03707d10a0e01b8976850300dc5834277806e2bd2137c037136509a601b89d284bf00dc551425d806e256212dc0371345038e2cb80c681b30364071425988a20062127c3231b8d091e464801884871c5c050423f85760c0c706423d8a0a006211bcdd1003108ce44c88bc8463313c0298c58845f0cfc063422d83e61f7a115c0230c4508a622492450cb2492a10bc0cd194612dc43b42138b9a029a108c01f12f9082669e801883ff15dc2b79259173a14742ec8ce283af173c0eb412f836a49cc06385b100ae3b6a088c17d1ce1009e30681ff04222da44b18111155a488451f812f004e221c5b98b6d141a393c573412f84122dbc36188ae822304bc4b1820916de22bc14582a30d8604445b582e704dd08460ff805316de082634e8b6683ff304c5b8412f947e005c4574007800e04ba0f9c0071809039e00380e683db001c47e41e1800e0c520edc007105d07660038bf883af001c12741c9800e395a0e3c00713e506ee00384ba8353001c625419d800e116a0cdc0071031062e0038c7e82f7001c3c14171800e1a22004c007001105be003924c82d3001c87a4165800e05ba05cc0070171054e0038ace8297001c6644149800e1a3208ac0071b9d044e003926e821b001c67e40cb800e2b4a055c0070661029e003867c8143001c3214093856e37c2046c4df0781022e0bf8172806f00dc68840879b4210e203eca6506d611f4043407986ae0da45da40758b3a031a02cc4d3018d013e00387f080930544045402f8856031a015c343018d00660468a2f00a62ddc03a80ca800f00640ce8007029619e432386450cee192c01583b7076a187c9468241082605242d38a0f02e100ae0158115033a001c0a586470c8a19dc3258da50b4e4a34120402b800e4ad4659401980c6001a005cb57019e290a003c04900b218d401783030016001c00c8a530055006693c802f03760064318800b0b1a0e0c003851d0cf218d432286490c66071c21b80491a2e19fc01b9259009e2e7432885d90a161e14049810d06b5016668b86450c62002c2c68037173a384c6dc857f1c49013e00381bb0032071c21b853707b101260c78006805f0624003402b8c8a01f2005c0070c6a063c01581a30312002a015c007031e052c32386350c8a19dc3258301047606a42d181890b4e350c6c58cc31b29006601580191b7e32da00cc0191b7e391200cc649018e0e5c6de8e62800f19143248633009e001c0638019094a01e47228397081100ae3228649150100666df8007814e013c0e381bb0bf6052c322864900560ec40038df51c6a39943e881fd0d7e1cd400c8db309c900660a58df50316388438c817f1b01001e0a583b1095e0e0c16785fb0c8a1924272848b1b6603b40c580071bd637b46f3832908420de495c8019014205fc6b440198092052c305819b1b920afc91640078092028c00c8421000e38e47128789048e)) (q (ReplayFast.packedGroup 6 0x335c02a425b9372166413e42558332346c15992270e762232128c03f24da014c21c424f80c2015c77c41f9842207e2124c141255d081612c820480e704b403942418a32084a11fc0c5025508f611781331b5d08d65b5852718b908c609691e5075d08b61eb80fe826b15441a28134803303c400c42159d12409c0de901c84232c9c01f420b9e4e13b479642038406351a0ffc23524b907d679989b11d59068e0d190e521de06f475f41a3834607640f28ec483473aec0e990e8826f01fc43a81d303ca0b1a048d027201e1814814406f87a207942964065807e019402981fe80cb00fc032820b00de08a404886e924da493c23e820d012610ec0fa81371ee50246037820b0452145c032809110ca22ec2d6821107fe022e432813701160baa048c22900ca49cc2c4858d0122073a008ce73037a0042048c0230226068c04888a1042908a671b803e80df00fc52b806e81e7493c01f406f80de1102056c98323ca1db2037c03f249e38dc23c826100de03fc0c4820480df00fc032924f24e60984593819908fa38dc002820b0af223c407986dd030a10ec11283530546052401280ad150a069495f806f044e3af475d870f1d1d089e0de8d5a80df01bc0de8ec2844b00fc374924f07c60b9a079c03f00ca2c9c00288f1249e49cc13086e907c611f471b820b0c4210ec1738093029206ec07984c284170d7c1b2843a840b039c11e41f98092297a032c065054a07e4102800504d20a840d4835d15d9081603281ff0b3507e603282a50d2e07e41ae8aed0b3209ba0fcc69700ca0a940d4826e80cb08140fc869700ca2e120fcc20503f200145cf859912e508160fc80530407001454241f983f207fc52b81e712de08060d28c6683ff0d7442041f98bf6295c03a91e508720d8c13a41f384b2039c24141e780ea06a44b740c7870a031a0f2c38f018d076e1c580c683b30e4406341d7873a031a0e9c3a9018d06f61cb80c683570e4c063405780ae031a0d4c5a5018d06962d880c683430e6c063419d8712031a0c8c3a3018d053e26680c6828f10bc063414186ee031a099c4c5018d04b62db80c6825713ac230410989d60f6200cc50700310406284801881ff142c00c40fd828e006207dc537003103e627b801881e3050400c40eb8a260062073c50f0031035e3378018817718341bf40b78c1a0812059c05304b902c615b823e815308c4152409d8c1a0802042c05307a901f633680f080ef00145d940738c1a0e62034c0530635019e31d81a8809b0cdc0ec403f8d020014685401183fe00447cb82251f3d004603b88aa800f1f1c92740058d86005c008860d007e0064033805300d2292403e8007000a02ec02640058d860044306806700a601a403e8007000a173c30f8073249e1f1c0cc84a324da031c0f39291047101f600b8a49172225b44ff8b9915e2003c6248c98809b01346084007807e004407c866d000d01a622e807d00ce014c4b48085002203e403386e9249e014c002803f0d86005c3368d3702de2b7c15d82bf00d215bc24f81db24da11cc0638875013a16944fe409d80ae1b5c764409b83ce031a042c01100ce493c0298005007e006430680170f8e117430f867b016202144c181e5112a24fc4d6890712a90216946806324da232a03ec011000a18343618085043a027422e80a900fa026c94680b301620792059c29d111a16640e240b18d8604aa04dc0050c3e173403380530d8634dc0e8825d032101f600880f900ce014c042924f000a00fc30686c30152187c33d85cd0162026c09880c700fa035a04dc017029e026a058c0170cda06745938bc51b5902a600880f90c1a019c042809d0dd2493c00286c30cda4b2c15d816f0152127c2b740a98022019c92787c70c1a021404e8005007e1b0c04d8131018e019c00880f9249e1b0c37485b1000a4b2c15f87c70cda039c2398874813b005c4918937044e254a04dd24f095e006400b866d03b600dc69b8936800f1684487800700d1021600285cf047601ce00880f91c1a26dc3c24069800a250a033c0110c1a38240398aed00ce1b4413b82270165019e00b8d05000a173c0088067010a00440588067802203e4033830b0ade147470486c3054a00fc00c8d93121e09dc2a9827100d204b471140698452009a033c07315da1b0c1528005007e006400880f900d215bc487818900ce364c3ad80c70b2e471c84f8377026604b41404067800a173c30c85d900223824039803f00321b0c03382830faa1bf40fc4067807e0a6a002c01101f203fc0028262809b2c6c90b8c50806f00dc0da803915d62d5c13882948073049c0d2871c806f254c1388227124e2c4c4954005807e004407c860d0d86005c4878005064611742b7851d031200dc4cf80b0800b004407c924f08ba088c00b8039007e1834361866d03b6080c1918a7910de1e14136804d045a4a341e4817300ce35746988893151e2be41288127019a00143978b2280cf005c0138127117e22ca026c01101f20c8c01f80390cda1b0c0ed878504da21bc53c8203249e138c1c1800708ba183415180170cfe17ec0f9809d133e0f6492784e3070612bc00c80170cfe026c026833b022e019c58981268137346c43a809b021e03ec052ce9103be3a4a04dc2ad03ee31da026c07f10ea013405480a50136040c7e68fd11f9e158c01683e08137) (ReplayFast.packedGroup 6 0x394131803f00a20eec0018169034223da014c03f006600b48cb914103d600a407b897304be051c1734029805a00cc8a0919703d602bc12f804100520af482c81030302432a020c199257e432a014d14123160a8c02080290d724aa40e19112808300fc0b580412196137c08c9194808301040a88cfb17b22ed464940298fb63e8c0148a8c806700fc01680af04be02140468151057e0aec82c80b52316040c26f90cb01ca05ac0af814d0fb63e8c84d80b122ea00cc889408d807e465c12f80f705ce03d4889832503ee09f48c54085807e000c02880af011a075491681cf0036007c011855d0226021407c83c109ba137c0e4812b01d6371405340f9807e11dc0e388f71ac614648ff8264811b000c02880af04be054415b808d01f2380c0558f6700120efc66e8c5509f605a4132408d807e05bc0e88e03011a4592085c00504d5036e85d803e816b46540859058812f1a5400b8936808b0a2c00b80db12e500b604b81e3008a00b415180a2808b07d404b81e300a202bc05a815119f6011489a83bb04ae23dc3ad8608808b054467d800300a244d492983bb008a380c5da80a1225233b4263841b226102d604b81e30147097c0ab801d803a097a016c1e3014600b40ac8244812f07d405781bb22ca06bc05780f90376028c0ef90fd005a2a3435d86c501ca2f4c0a680b5012e41247ca810302d642e20efc1d1015e095c001825f05ce380c15b82bb0012238a0ddc28b002e036c4b981af83fa07bc89a40f980a20eea057c0af204e06bc07c800512e607e4131900c81f302bc813826501f102be81380af037603e607c900c837702bc135419d85264afa07cc1f90c1102be01f8005035e344c07c8da302d202bc0758109030a06348108fe109da409207cc199244e3fd2057c03f0b9e185c0d7800512e606748138d131b4602bc80381df1ffd02be2458d1304be02bc0f688f101f106be01f819d091606ec12f82cf0cfe036c0d7828b088a23e402982e7249e12bc233879b0df61a5c03681fb04fe0b24107830312920614057420f807e06ec06d828b033a097c92784af035e11142338697059e1e6c37d806d063a0b9a0fdc8b51ffd067601f819d041e009a0fcc1f11ffd0776107803e837700fc936819c83570dec619419d833a409a0d0c05304d5067680e82150356067481183c9202d055e1738973028f0a2c06d40dd807e04b452581a500a6291206dc6970cfe290c0a88967028e037419280db00a9037606e911f22b2077c8e540dd82a2053c192830d01b9053e0a880f4828f19fc0a340df81be0eea0a3c30b02a2051c916868517c9051e0a88be500aa04fc87e913503d64ad476a413f827e45ac0fb92b51dd504fe0ef81dd256a3cba06dc0db027e4ad4785413f81b6054419280f5023b4ad47758ed503be3cba06dc15101b60c9407a811d025343f40f59134823b07740fb916a81bb3c2c06dd11f03ee472a06ccd15007d01660a7805916ad02de0a381fa80c301840fa80e704b2036405b848081b300fc26f8199244e099c04d803f09be02de1339227033225cc0d1806500ae3b12024c04904bd018601f80b700c207cc26f81f901b2091c1e4897300ae08ca06cc03f03e6137c12c81f9048e039c06b897300a6230c72e836902ae099406c82e700f20284116813f10bd0366306824e816f00fc07380d70251018605b803f01b6096407984df00c2035c0738da301ba03541a581690dd20b9c06c80930375036621c8b8d12e6068402b85f11e5e3cd476d80d9023902de06e80db050a07d401f897300c2015c5278a0515ee06c4119805302ae2ea409680b68467293c4b98a0503622e5c0d28eda83ff03c4119883f030607fa134c0571e19099e9448cd7048d0976442800510e108c6108802683eb49b401f401981d600620ebc1f5046207940eb423184623c8206cc1b501b108c678d84ed1d5104d6066819502690806022836c802700fc92e8403002610e2048c5ff021e02420d0c1e7046208020c8c1d519ee0432082c191033a3c72063c0c703a606840f28f10818f041478c80c71e4509568f981db1e5d07a60ce83d0810f013c043406f80de092a0ebc20b1d5506de0db81d303423c5a0dbcf2d03224772082c1d703b2475201dc0cf010600ea069c017064a012e01f81051252386c66b811101a6012c0f492be81a7034c04d81b703450416069804b03d209e45e8825d03324afc04d81b700ba011408241b787fa0fec133410597a2095433881c904d1034e21d804b03d209740db404b84f22f44082804b08b209a2025c285086a103c21a80d30272012a082c03f04ba09e45e8893b12520444271810483d300fc02a81e9127609e4338826d1a4205c4137827503ba44b40ed912484eb00fc137827900aa19c40f4893b1a4205c412e8f231e32031c797804f087509be13681e904ba077c0f58ed3033a00fc12e893b04f219c402a8d2102e23b42136c03f04da07a412e893b02a203d413c867104de09d4773819d00aa34840b88ee484eb054407a81f7037a43e2137c03f1de2459c0ed916104d6013c029836a84db09740a880f51a6d09a61e284ac84ab0f1425541e9807e054407a82790ce2005c02a853119ae012410881991a36049c0f480531a3217d412a41e982e2260c0d2802b03d23c62130c15f0331097e374803e839318f423981c884bb))) (q (q (ReplayFast.packedGroup 6 0x540cc8181003e117c21b804d0052183c01180a6805306442c7402384be0b9c0b6829e803f048400dc441048210ea00ac01504c6006c33d861f01ea006c00a82630cf6187c01c401b8036002c00a8263003e029c30f863702a9007e12f81990046006c339801f24120adc0558025877601ea00fc1990046007c00a801b04c606640118d3700163b7a011d28d256a353a00fc01b039a19cc0cc801504c6007c01280390c3a084c2c3806a803f097c339801500d203cc1318199003e04c4023807b08e207b430e85d6803f006c00588b10ce60664034821300760eec0be8a888037097c079819900d20b9c00b80a300ce053c0e7801b003e008c2ae827b00b60d1c14f80c904c200a403e8041018d01f612f82e7002e060c0958101010a22c2033c17d01e601f40cc801504c601a403392c100b5019e12f82e7002e019c2fa861f0ce61d6c051845f01bd019e033858b0d220a7a03ec25f01e60b9c00b8181014601a40318121014e163c2fa85cd00770dac03d4015802a044412f8199002a0b9c01d8163063a343201dc0150ce2023401d4015833202e403e897f0172005c45880b9033205440c080c5009a01f48008bcf0b9e05b400a808b0b1903765a28521177901f60a8845e809b18ec026807c817306640c080b9018b1d448cd8168817306040cc803b0b9e02e40b2863b009a364205cc25f05ce060401d85cf02fe244c54b878b029100ee01d825e815f02bc05bc0b703ca074c74340b79d16076480f40b583ca06f4796401180220712026c04d1b05020e3068a85168a0d1408b40738c1a1a5c4388a8510f629ac0008a0480d702e405b8f8c80d301a400b805302b501a612f805300770b9c01cc00b116100de306910a801703cc48780b500160f2401b84e300e6117401c925306a2042c69b806900d649fc6b3823f199a00ea01cc45d04be183405a800b079200dc0398a79018a393c0a884af000a19b4135886f1a6e3e6415b806b0156110c1b992190106030c01c8862818b05440cc80e5018901ce0858072818b00140a880c506fa22dc2d58874818b03147fc8e7b03ee3f8a039c25f016a002c1e48d37057603ec2b7403784be002c23883c9016a0014336803724b207b410f403784be001415d821e801701cc09880b500160014132803b006e0eec07680dd0c7e1e1206ec0b500e600dc002800b04ca0eec22e813100764a34336814502a20372076c25f08ba4a34336815100d60aec31e856f031205cc06ed16519f6062a061c1510dad00ee0a8819901ca00ec14e889b01b9002e039813102a2030c0728199016a3474005810b018a03767f48fe303e23fe2062c00502a22efc0ce88731305002e0a880050015030e01b807302620eec0028151251a117444b88ca806f01cc09880b5000a19b40a8803701ca393c0618169087d030e306815122ca032408584af000a4b2c03581d108863ec404180c50e821a7443180c3052d03163698467024d020e0a88a4316ae01c45858786806f097c306810b00e604c4257800502a2020c15d806b0ade18f40628e4f087e486449e80fb0406220401b8884818b01cc085808300d618f422e8007026202d40028151018a48bc06e8127177e067406786a481bb0544085845d000e00140058a26818b054401d889b053a289a041d2cb016901ce002844100c601ea035c25f0cda0aec0f6925880b304c45ab403b8c1a049c06280e501ba00ec0d882970e821acc369882d004e077402b8059024a21843c3802b0c56260c02980730ed900ee306819901ca031409380dd04464afc4b3888b007607740138d0f00d61e6c36b86ed24a605744af403b8c1a049c4b384c901061b9408f80ed1ff2089c01d40dd8446183449b819914862efc2648ff901ba07740138b1f0d2e1e6c52786eb000a04941328051144d03de0678d84818f4a7c06340eb81d6023207ac01d1161031615380cd024d030e3aa8252816f031406180a080171e9c00540718f9a01c2022c0b7171900b628f8527171900a60798029005a02bc66b847d008900b6016825f005202bc66b852d01ea03dc14c80ab040103d601480af19ae011608180f8805b03cc057802904be335c296810301f211f407a802d06660d542ee8cfa805b097c66b852d020603e423e80f500a63fdc086810503ce00b4022410d99ae3cbc08680570089043612f8cd708fa3fdc29680f5020b35dc62a4103820a095207ccf1323be06f48e840f799f6080207ac6e1053205c205ac005016725bc34e89668163049c04bc02b045e2d1a016c12d173500a6014802d1dbd00ce34b8966805b077401481f5008a097c1738e4f000a25bc167809712a609c401388bf024d00a601680af005200cc09f8ed480674ad4057402d815e4ad4057802903ea00b476a852d00663cbc058801702a203d491681cf021a0c9401181a701f23c2c7898563137102c606d825f016214b415b80e519f6098c05980091c060eea059c25f05764964059816701d614640ee8eab11e2341c10540b38a5a023413540b183aa07440a89164807f02cc01f4007800e00fa029c053007d028e1f1803e80d301a401f408d9b4600fa042c8e1007d010626e803e80673b5477d81f11e5d00b608e803f00a64ad47978ed503e23bec1328d0924fe0742014c0af006600a409f8128805300fc01480af0146054407984df19f6) (ReplayFast.packedGroup 6 0x4c00588f1003600b4013401383ea11040fa8035003206140188033034601940098106806b0844017800511e207d400c80310066068c01a806521e643b4276908880670844017800511e200346d0805303ea009c4468983005a050407191f8806300346d0800500a607d401780190422017c04d888d01c6260a017c1f5042200bc102800d009200cc0188440806700bc11b8019004a066c23e8092805f003407e80e7001a00bc00f80ff078a063c13c865702f6491a017c00d039607fc1424019803e003401481990a2e03cc098808700f611f4017801901e2279a017c00b033200340798131010e00a400482110306006c28b807b08fa2cac0278da101ba00b411a81ab005e01d4047401f801a1904079847308de007c0cc81391ccd007e0798473026209641148211001600a40198039009a007c02f4039805208a401240338052084412c800b11e203cc2378473026208a4006804f1b42021c595807f008a00cc29080dd005a00bc612402981e604c4031401388fa010c014400d801607d4006819900750036112800d00b2004c02e87390f3a03cc2578211007223c45c6806302a208c4016849900c222d489b81bd1db101860cb82508077089400680590026017439c8b8d02a2290c575803904222d9c2248655210a153401d886d04a101760a8806d00e20324026c4b304a100ee0a88a4300c6084445a801f2162018402f4013842200e411288f102a20034521805900c6004c01d804d00ba12cc00f805f00c242c4879802d252901864c1812f257d017e4788027005a47e48f181db1e65017621d8058803f018c032809b003e260a026c957087500ee02c80630075004e006822515d605445218271171a03cc01c805900c6032423e847308f601b439c879d002600ee0cc8181009a10ea009c063013600ec07984af0422004c0b480768027009c009802d0caa0924446403984b2035c1128063001a084402e8237030a009c4b3803900ae2dea01cc967034a00e45c1807d1ecd017602c825901ce035c108809903c210ea02cc05904ce0174079807b08fa017c0c6802880bf03cc133807b08fa024c11b405d80b2060c02f40598422018c02c802d04610166478801b803602d48f881d31e4100e60d281a9025a02a200dd2051e6607648fc4013a57e01f47b389830946069405d400d80c20034009806100b2003410892890036019404f88f11d8a43cc290805712e5006e9448061001a027c0d1401380c6027c04d400d80b20184112800d0026006c084851707ea05da00dc063088210ec0c3805303c2013406183168027003411280f300c6018400981850072006c021c06510e9006e7f88639003500e628b847d0071004e00680630a2e084402c88f100c2188400980a68073054409d84410eea10ea006c08d044a03cc031805900c2084401281a300de11f4238800d00f20da405080af0ffa028c05e8028801b03cc1128063004a11f403780610346023428b821100b223c40a880af0146061402e8485007202ac04e804306de003405340a391e2043c0eb409d812605ca046c0f300c60184012847d011a024e0c28028811b0cbc23e817307ee0f5a03bc08d08710186079869712e601840cc800900c60094037847102de087c0048077101e098a030c22512e600240c0806303320544220843b00a617340268263043234dc18b81bf15be059400889e313da28a402b81a9033d017e0cc8517046e057c0b0817880b31a5c0304033836e21d2014c137016e01fa00ec01d00521a5c5c240298bb2256c014401f834a4afa00ec03300be049c00f81a9003a178c2bc80591496033c02b80c10b02018c7788e8b22ca074202cc01f00ae06a402c805f003a014c093801f0bce19fc2c08a8500ae06a40158a49036a15b438a809c80bf007c1088027028206a402b805980c63c8a00fc01d0bc6176400f86971711007e0fa84fb01e612bc02981270d2e2e0c5218b450a9e16641c3401d803a054446a401d8bce15e433f82a3003a007c02580d3006607040d4805f1121007e2f385e3174200742f3805303ba009c5c8896d01de153c0e08599003e09e40a78bd1209d007e151867f15e2017c139801e803b0074126401f8546194c00f87470e921f8c35e858503ba009c34b8495089211142468059024e41dc90f81f2803b0a2c15180da8017002c00e408b8c1a03da042c60d0269020e306821680fb024c12f406d8c1a01b2000c60d000101ce306830880d718343d840698c1a0a3a033c60d0bed016e3068860808f18340914039856e097a011c60d052d007e30682ae802b0544069400984be00e407980150332008c02787c70302084409884410b9a013410e801f035a011c9088de102fa05fc04990350986002441d803a809b05a48cd803b849607a41e74039804603cc00a819902fe060c01c843709c600ec90c84ac807703cc00a8023007210dc27185cd0332007c0be817f08ba1f1c0348151009e08741318519030612b431c845902ca2a940088411124621c40978a8480731174458402384be007c0a880f3002a06040be817f08ba1f1c03484af087604c40ee809324c60c0c01180390106016201cc60d10e201cc5158a6b22de009a011c25f002a10fc0c0801f02fa024c181820d044206642e7823b0c26256c0b288f4803f007c22e8d4b039e17d42ae8588803f)) (q (ReplayFast.packedGroup 5 0x23aa007c00d024e077401386ff088a119c011879a8003003400780010026002400c875b086e233c1314019801a0004101804f04ba00bc0da81270056069400c8069011627a200cc00d040600bc0d2800f000200240b4846b00060062007c00f00662e6c00286ca806717ec009400180260004101800b04ba03cc2578033168a00dc46d4033801a049c34b88e716a22e940428972800300d40058001003e00cc01cc00d03ba009c09380f3095e48e43c8925100722d145c68cf5170d00e634b920d16a20f1c5d24033801a080c0058033024d000600682030016049c0008033868a03a434b8b44800303cc2578033000100d6101800b002600d42138039055228ea01cc00d024e00ac12e8b4501e612bc5c38001006e173c46d861712ce007c2ec81a5122d00d60068203024e00ac12e8035168a03cc2578b87000200dc46d801f0fca36ba01bc00d024e034408d8966800300345c3800f170a0024426812704ba27e40dc805b00ce13c4064800111b608245754035801a080c093802b001604cc51d8033001a049c12e803501a2046c69f4035801a049c0158035003e17aa01ac00d024e08f43cb86ab1c8e21ea019c00d024e097434b8a05037200da007c00f006300a4101400f80220974067825d005e003c12e802f036a1efc011c6fb004500be05980051dbd00b606b82408053014c0094025819a3a2a00fc0d701d5006e0068127096e009a00cc00d024e018c1258f1902d2025a009c00b11610046093800d802209ac008802901e607d400f8211000a003421d802508f235ec0138099040a00b400d400d801a14540bd8262802300c40178013042207d4024801f001a19c4008875f077236ec0a58e430286028440888328023004401a81f5005200bc00c843b011200940d1803f006500d60fa800d0ce239b42e78bac802300a4018802f01e607d400c800d0ce2110401281a3067611e43b680110696260c05684a3006a081c43385d9012100d601481f508820094017800d0ce2004473687dd04710046014801903ea11040d18025005e007c006867113d60a7400880cb043500c6017821103ea012407980311a4600f423e802502762fcc23d800d087611042e6832b082100c60068671003e00c414381531cda07d4079847b059210e423e8cd7004900c6079847b042207d4024802f08fa038401e802500621102019c29d04360042018c00d0ce2029c009801f0592183c7bc8152805f006428b802f02ea0354018402f842200340fa8049027a00ba018c21103ea0124006802f805e09fc06d402f802603cc00685170032007c338824308fa33cc08a401383ea018c0fa802f0422) (q (ReplayFast.packedGroup 4 0x111434b8ab1170e154400b86b7040e3f043e787951a3e328c5a2824111b5007e0a8801c80330774004401581b200a400480f30082004c002802f002a0044000802702a21954222869717062ac40778b870aa2005c0a786ad014a3a8a00bcbe515d609cc35a806a802b00a41018029001200bc0798013000a01040088001004e2e340a88abd001a064c913800f0a3e126c28c80230071003e008800501ae007c1208a0516a22e940d980be801b00a4002800102a22af407780110106011c47386e50dc61e4c3ce8d1f1f9600b45a84009802600cc00a806300220024006828d00a6005c120800f00563c2402b896912d6038c8e140178022002401d800d80a600cc0258063002e05447ee827d04b6003402b8f19001e008446080190049008604080328013014c019804b00c6005c0a88009004209f44dc800d17ca069402b8ec51e32065401a800e804300cc00b81510042014c017803d005617346b08036807b00bc019801702a20084029801500c600ec120800f00ae3c2201dc02f006f014c019801500c6015c01b8199034a260c75b4037806600540318268806b0204460403380520002006c00d012900ae00680b0804700340744019801a27c2007c00d06d50006006825d024e080c01781b5002603cc00284af0002003c01581a500e6) (ReplayFast.packedGroup 3 0x58009000600cc01480050022001c0008b83171a2ac400c801b004e0fc407780f3076e0ed40098017003a2d1468f8c970f2e1b243848b86800f4a34001400582a200ca000c0130052002400180150d2e00140ee803101b200040138151002e03cc01783f1157a4a340038b51076a03bc0068c97244e0ac400740178006002494685cd0eb64ad4131822b00aa2a5a00ac051000700a40008009002600140ee801500060544017801700222af40138ba5171a007c5a885cd1ac2489c04188e6803f00c400a83eb03ee02fa00bc0090026007c0a88031000a03cc25781dd002a000c00880270caa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32338 : (runProg 6 (evenMask 217) (s32338,get4 s32338 0) p32338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h79 h82 h84 h87 h94 h96 h99 h112 h116 h117 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R Z7092 u82 82),(R u1 Z4 1)⟩,⟨Z994,(R (R Z5244 u32 32) u96 96),(R Z7835 u116 116),Z994⟩,⟨Z1965,Z5751,Z1965,Z1965⟩,⟨(R u64 Z2886 64),(R Z6542 u99 99),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z293,(R Z4715 u117 117),Z7298,Z293⟩,⟨(R u121 Z1276 121),Z5396,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2183,(R Z5871 u117 117),Z2183,Z2183⟩,⟨(R u64 Z3219 64),Z6736,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z5029 u112 112),(R Z7498 u82 82),(R u12 Z550 12)⟩,⟨(R Z1495 u94 94),Z5549,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z6120,Z2336,Z2336⟩,⟨Z3472,(R Z6841 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5135 u84 84),(R Z7668 u99 99),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1791,(R (R Z5631 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2632,Z6338,Z2632,Z2632⟩,⟨Z3674,(R Z6939 u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u112 112),Z7158,(R u65 Z32 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5301,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5796 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2939 57),Z6590,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4925,(R Z7375 u116 116),(R u7 Z339 7)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5427 u117 117),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2219,Z5990,Z2219,Z2219⟩,⟨Z3319,Z6760,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z570 12),(R Z5059 u84 84),(R Z7538 u82 82),(R u12 Z570 12)⟩,⟨(R u79 Z1595 79),Z5579,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2404,Z6176,Z2404,Z2404⟩,⟨Z3525,(R Z6866 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5161 u84 84) u117 117),Z7740,(R u1 Z823 1)⟩,⟨Z1833,(R (R (R Z5647 u32 32) u96 96) u117 117),Z1833,Z1833⟩,⟨Z2674,(R Z6382 u82 82),Z2674,Z2674⟩,⟨Z3719,Z6986,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4411,(R Z7204 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z1128 u82 82) u94 94),(R (R Z5344 u32 32) u96 96),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),Z5826,(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2963 121),(R Z6634 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4953 u32 32) u96 96),Z7428,(R u65 Z428 65)⟩,⟨Z1379,Z5462,Z1379,Z1379⟩,⟨(R u12 Z2251 12),Z6028,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3359,Z6789,Z3359,Z3359⟩⟩,⟨⟨Z635,(R (R Z5084 u84 84) u117 117),Z7583,Z635⟩,⟨Z1724,(R (R Z5599 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2461,Z6236,Z2461,Z2461⟩,⟨Z3569,Z6889,Z3569,Z3569⟩⟩,⟨⟨Z926,(R (R Z5183 u84 84) u117 117),(R Z7768 u116 116),Z926⟩,⟨(R Z1870 u116 116),Z5685,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2735,Z6428,Z2735,Z2735⟩,⟨Z3786,Z7026,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4539 u117 117),Z7254,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1207 u32 32),Z5370,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2131,(R Z5851 u112 112),Z2131,Z2131⟩,⟨(R u64 Z3088 64),Z6690,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4987 u32 32) u96 96) u117 117),(R Z7466 u116 116),(R Z487 u76 76)⟩,⟨(R u12 Z1410 12),(R (R Z5509 u32 32) u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2289 u112 112),(R Z6074 u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3430,Z6808,Z3430,Z3430⟩⟩,⟨⟨Z680,(R (R (R Z5117 u32 32) u84 84) u96 96),(R Z7610 u116 116),Z680⟩,⟨Z1754,(R (R Z5615 u32 32) u96 96),Z1754,Z1754⟩,⟨Z2560,(R Z6296 u82 82),Z2560,Z2560⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩,⟨⟨Z975,Z5206,(R Z7813 u116 116),Z975⟩,⟨Z1925,Z5706,Z1925,Z1925⟩,⟨Z2829,Z6492,Z2829,Z2829⟩,⟨Z3833,Z7063,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4123 u84 84),Z7107,(R u1 Z11 1)⟩,⟨Z1032,(R Z5261 u112 112),(R Z7852 u116 116),Z1032⟩,⟨Z1971,Z5766,Z1971,Z1971⟩,⟨(R u64 Z2896 64),Z6560,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4905 u84 84),(R Z7305 u116 116),(R (R Z297 u69 69) u72 72)⟩,⟨Z1282,(R Z5402 u112 112),Z1282,Z1282⟩,⟨Z2188,Z5958,Z2188,Z2188⟩,⟨(R Z3237 u61 61),Z6743,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u12 Z554 12),(R Z5036 u112 112),(R (R Z7505 u82 82) u99 99),(R u12 Z554 12)⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨Z2345,Z6132,Z2345,Z2345⟩,⟨Z3498,Z6848,Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5141 u84 84) u112 112),Z7693,(R u79 (R u71 Z746 71) 79)⟩,⟨Z1821,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1821,Z1821⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),(R Z6352 u82 82),(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3689,(R Z6947 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4263 u32 32) u96 96),(R Z7172 u116 116),(R u1 Z36 1)⟩,⟨Z1082,Z5306,Z1082,Z1082⟩,⟨Z2041,(R Z5801 u112 112),Z2041,Z2041⟩,⟨(R u57 Z2946 57),Z6600,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4929,(R Z7398 u82 82),(R u7 Z343 7)⟩,⟨Z1349,(R (R Z5432 u32 32) u96 96),Z1349,Z1349⟩,⟨(R (R Z2239 u99 99) u123 123),Z5998,(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3324,(R Z6772 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z605,(R Z5065 u84 84),(R (R Z7547 u82 82) u99 99),Z605⟩,⟨(R u1 Z1663 1),(R (R Z5587 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6192,Z2415,Z2415⟩,⟨Z3533,(R Z6872 u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5168 u84 84) u117 117),(R Z7749 u99 99),(R u65 Z854 65)⟩,⟨Z1837,(R (R Z5651 u32 32) u96 96),Z1837,Z1837⟩,⟨Z2678,(R (R Z6394 u82 82) u116 116),Z2678,Z2678⟩,⟨Z3738,Z6993,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4435 u32 32) u96 96),Z7222,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),Z5831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6646 u99 99) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,Z4967,(R Z7437 u99 99),Z440⟩,⟨(R Z1390 u123 123),Z5476,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u12 Z2255 12),Z6040,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3378,(R Z6794 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z644,(R Z5088 u84 84),Z7589,Z644⟩,⟨Z1735,(R (R Z5603 u32 32) u96 96),Z1735,Z1735⟩,⟨(R u64 Z2471 64),Z6248,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3577,Z6893,Z3577,Z3577⟩⟩,⟨⟨Z942,(R (R Z5187 u84 84) u117 117),(R Z7781 u99 99),Z942⟩,⟨Z1885,(R Z5692 u112 112),Z1885,Z1885⟩,⟨(R (R Z2744 u54 54) u61 61),Z6450,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3800,Z7037,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4595 u112 112),(R Z7273 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5376,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2160 u58 58),Z5855,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6708,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z491,Z5000,(R (R Z7472 u99 99) u116 116),Z491⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5513 u32 32) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6084,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3437,Z6812,Z3437,Z3437⟩⟩,⟨⟨Z687,(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z7617 u99 99),Z687⟩,⟨Z1758,(R (R Z5619 u32 32) u96 96),Z1758,Z1758⟩,⟨(R Z2584 u58 58),Z6306,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3642,Z6919,Z3642,Z3642⟩⟩,⟨⟨Z979,(R (R Z5222 u32 32) u96 96),(R Z7820 u99 99),Z979⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5718 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2839,Z6500,Z2839,Z2839⟩,⟨Z3840,Z7071,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4163 u84 84) u112 112),Z7132,(R u1 Z15 1)⟩,⟨Z1046,Z5277,Z1046,Z1046⟩,⟨Z1975,(R Z5775 u117 117),Z1975,Z1975⟩,⟨Z2908,Z6572,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4912 u84 84),Z7332,(R u7 Z305 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5407,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2196,Z5970,Z2196,Z2196⟩,⟨(R Z3261 u128 128),(R Z6750 u82 82),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u12 Z559 12),Z5045,(R (R Z7515 u82 82) u99 99),(R u12 Z559 12)⟩,⟨Z1568,Z5564,Z1568,Z1568⟩,⟨(R u126 Z2382 126),Z6150,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z6856 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z754 79),(R Z5148 u84 84),(R Z7714 u99 99),(R u79 Z754 79)⟩,⟨Z1825,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1825,Z1825⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z6360 u82 82),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3707,Z6961,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4299 u117 117),Z7192,(R u1 Z40 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5314 u32 32) u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,Z5809,Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z6610,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4938,(R (R Z7409 u82 82) u116 116),(R u1 Z392 1)⟩,⟨Z1364,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1364,Z1364⟩,⟨Z2243,Z6008,Z2243,Z2243⟩,⟨Z3333,Z6780,Z3333,Z3333⟩⟩,⟨⟨(R Z621 u15 15),(R Z5070 u84 84),(R Z7552 u82 82),(R Z621 u15 15)⟩,⟨(R u65 Z1694 65),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2427 u15 15),Z6204,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3547,(R Z6879 u116 116),Z3547,Z3547⟩⟩,⟨⟨Z875,(R (R Z5175 u84 84) u112 112),(R Z7753 u99 99),Z875⟩,⟨Z1855,Z5661,Z1855,Z1855⟩,⟨Z2682,Z6406,Z2682,Z2682⟩,⟨Z3756,Z7003,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4451 u32 32) u96 96),Z7227,Z141⟩,⟨(R u7 Z1146 7),Z5352,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),(R (R Z5839 u112 112) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6660,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z459,(R Z4975 u117 117),(R Z7442 u116 116),Z459⟩,⟨Z1396,Z5486,Z1396,Z1396⟩,⟨Z2259,(R Z6048 u82 82),Z2259,Z2259⟩,⟨Z3385,(R Z6798 u82 82),Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z5101 u84 84),Z7593,Z654⟩,⟨Z1741,(R (R Z5607 u32 32) u96 96),Z1741,Z1741⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z6897,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5191 u84 84),(R Z7798 u99 99),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1897,(R Z5698 u117 117),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6464,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,Z7047,Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z265,Z4639,Z7280,Z265⟩,⟨(R u57 Z1242 57),Z5382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,(R Z5859 u117 117),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6716,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z519 u15 15),Z5011,(R Z7484 u116 116),(R Z519 u15 15)⟩,⟨Z1447,(R (R (R Z5517 u32 32) u96 96) u117 117),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),Z6102,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,(R Z6816 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z696,(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z7632 u116 116),Z696⟩,⟨Z1762,(R (R Z5623 u32 32) u96 96),Z1762,Z1762⟩,⟨(R (R Z2608 u82 82) u116 116),Z6314,(R (R Z2608 u82 82) u116 116),(R (R Z2608 u82 82) u116 116)⟩,⟨Z3649,Z6924,Z3649,Z3649⟩⟩,⟨⟨Z983,(R (R Z5236 u32 32) u96 96),(R Z7824 u99 99),Z983⟩,⟨Z1952,(R Z5733 u112 112),Z1952,Z1952⟩,⟨(R (R Z2873 u87 87) u117 117),Z6512,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩,⟨Z3861,(R Z7075 u99 99),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4191,(R Z7150 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5292 u112 112),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1986 7),Z5790,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6582,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4919 u84 84),Z7347,(R u7 Z335 7)⟩,⟨Z1317,(R (R Z5418 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2210,Z5980,Z2210,Z2210⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6755,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u12 Z564 12),(R Z5052 u117 117),(R (R Z7524 u82 82) u99 99),(R u12 Z564 12)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5572,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u126 Z2394 126),Z6160,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,(R Z6861 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z5157 u84 84),(R Z7732 u116 116),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1829,(R (R (R Z5643 u32 32) u96 96) u117 117),Z1829,Z1829⟩,⟨Z2670,(R Z6370 u82 82),Z2670,Z2670⟩,⟨Z3713,Z6976,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4371 u32 32) u96 96),Z7197,(R u1 Z45 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5340 u32 32) u96 96),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z5818 u112 112),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2959 121),(R Z6622 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4948 u117 117),Z7418,(R u65 Z421 65)⟩,⟨Z1370,(R (R Z5440 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2247,Z6018,Z2247,Z2247⟩,⟨Z3351,Z6785,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z628 79),(R Z5078 u84 84),(R (R Z7566 u82 82) u116 116),(R u79 Z628 79)⟩,⟨(R Z1706 u99 99),(R (R Z5595 u32 32) u96 96),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u79 Z2446 79),Z6218,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3563,Z6885,Z3563,Z3563⟩⟩,⟨⟨Z882,(R (R Z5179 u84 84) u117 117),Z7759,Z882⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5673 u112 112),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2686,Z6414,Z2686,Z2686⟩,⟨Z3778,(R Z7021 u99 99),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4467 u32 32) u96 96),Z7243,Z164⟩,⟨Z1195,Z5361,Z1195,Z1195⟩,⟨(R u121 Z2123 121),(R Z5844 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3032 57),Z6680,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z483,(R (R Z4983 u32 32) u96 96),Z7448,Z483⟩,⟨Z1403,(R Z5493 u112 112),Z1403,Z1403⟩,⟨Z2270,Z6062,Z2270,Z2270⟩,⟨Z3424,(R Z6803 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5113 u84 84),Z7600,(R (R Z676 u30 30) u46 46)⟩,⟨Z1749,(R (R Z5611 u32 32) u96 96),Z1749,Z1749⟩,⟨(R u121 Z2542 121),Z6280,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,Z6902,Z3608,Z3608⟩⟩,⟨⟨Z971,Z5200,(R Z7806 u116 116),Z971⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5702 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨Z2825,Z6476,Z2825,Z2825⟩,⟨Z3823,Z7058,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z270,(R Z4671 u112 112),(R Z7293 u82 82),Z270⟩,⟨(R u121 Z1268 121),Z5389,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2173,(R Z5864 u117 117),Z2173,Z2173⟩,⟨(R u126 Z3205 126),Z6732,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5019,(R (R Z7494 u82 82) u99 99),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5523,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2325,Z6112,Z2325,Z2325⟩,⟨Z3455,Z6829,Z3455,Z3455⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5131 u84 84) u112 112),Z7646,(R Z703 u94 94)⟩,⟨Z1787,(R (R Z5627 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2613,Z6328,Z2613,Z2613⟩,⟨Z3661,Z6933,Z3661,Z3661⟩⟩,⟨⟨Z987,(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z7830 u99 99) u116 116),Z987⟩,⟨Z1959,Z5742,Z1959,Z1959⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),(R Z6528 u116 116),(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3868,(R Z7080 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4071 u32 32) u96 96),(R (R Z7093 u82 82) u116 116),(R u1 Z5 1)⟩,⟨Z995,(R (R Z5245 u32 32) u96 96),(R Z7844 u116 116),Z995⟩,⟨Z1966,(R Z5754 u112 112),Z1966,Z1966⟩,⟨(R u64 Z2887 64),Z6550,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4723,Z7299,(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R Z5397 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2185,Z5872,Z2185,Z2185⟩,⟨(R u64 Z3220 64),Z6739,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u12 Z551 12),Z5031,(R (R Z7499 u82 82) u116 116),(R u12 Z551 12)⟩,⟨(R Z1496 u94 94),Z5551,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6124,Z2339,Z2339⟩,⟨Z3488,Z6843,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5136 u84 84),(R Z7672 u99 99),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1818,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1818,Z1818⟩,⟨Z2635,Z6340,Z2635,Z2635⟩,⟨Z3675,Z6940,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,Z7163,(R u65 Z33 65)⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R (R Z5798 u112 112) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4926,(R Z7377 u99 99),(R u7 Z340 7)⟩,⟨Z1341,Z5429,Z1341,Z1341⟩,⟨Z2222,Z5992,Z2222,Z2222⟩,⟨Z3320,(R Z6762 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u12 Z571 12),(R (R (R Z5060 u32 32) u84 84) u96 96),(R Z7540 u82 82),(R u12 Z571 12)⟩,⟨(R u79 Z1598 79),Z5580,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2407,(R Z6180 u82 82),Z2407,Z2407⟩,⟨Z3527,(R (R Z6867 u99 99) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z849 65),(R Z5163 u84 84),Z7742,(R u65 Z849 65)⟩,⟨Z1834,(R (R (R Z5648 u32 32) u96 96) u117 117),Z1834,Z1834⟩,⟨Z2675,(R Z6384 u82 82),Z2675,Z2675⟩,⟨Z3722,Z6987,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4423 u32 32) u96 96),(R (R Z7208 u82 82) u99 99),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5827,Z2083,Z2083⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6636 u99 99),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u65 Z430 65),Z4961,Z7430,(R u65 Z430 65)⟩,⟨Z1381,Z5463,Z1381,Z1381⟩,⟨(R u12 Z2252 12),Z6030,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3372,Z6790,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R Z5085 u84 84),Z7584,(R u79 Z637 79)⟩,⟨Z1726,(R (R Z5600 u32 32) u96 96),Z1726,Z1726⟩,⟨(R u64 Z2462 64),(R Z6238 u82 82),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3570,Z6890,Z3570,Z3570⟩⟩,⟨⟨Z938,(R Z5184 u84 84),(R Z7774 u116 116),Z938⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6440,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3789,(R Z7029 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4543,Z7262,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5371,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2136,(R Z5852 u112 112),Z2136,Z2136⟩,⟨(R u64 Z3090 64),(R Z6694 u116 116),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4988 u32 32) u96 96),(R Z7468 u99 99),(R Z488 u76 76)⟩,⟨(R u12 Z1414 12),(R (R Z5510 u32 32) u96 96),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z6076 u99 99),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3432,Z6809,Z3432,Z3432⟩⟩,⟨⟨Z682,(R (R (R Z5118 u32 32) u84 84) u96 96),(R Z7612 u99 99),Z682⟩,⟨Z1755,(R (R Z5616 u32 32) u96 96),Z1755,Z1755⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z3632,(R Z6910 u99 99),Z3632,Z3632⟩⟩,⟨⟨Z976,Z5207,(R Z7815 u116 116),Z976⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨Z2830,Z6494,Z2830,Z2830⟩,⟨Z3835,(R Z7068 u82 82),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4127 u84 84),Z7112,(R u1 Z12 1)⟩,⟨Z1038,Z5267,Z1038,Z1038⟩,⟨Z1972,(R Z5768 u112 112),Z1972,Z1972⟩,⟨Z2897,(R Z6562 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4908 u32 32) u84 84) u96 96),(R Z7314 u82 82),(R Z298 u69 69)⟩,⟨Z1288,(R Z5404 u117 117),Z1288,Z1288⟩,⟨Z2189,Z5960,Z2189,Z2189⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6746 u116 116),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5038 u112 112) u117 117),(R Z7506 u82 82),(R u12 Z555 12)⟩,⟨Z1553,(R Z5559 u112 112),Z1553,Z1553⟩,⟨Z2346,Z6134,Z2346,Z2346⟩,⟨Z3500,Z6851,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5142 u84 84),Z7700,(R u79 (R u71 Z748 71) 79)⟩,⟨Z1822,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1822,Z1822⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6354 u82 82),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3690,(R (R Z6952 u82 82) u99 99),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4271,(R Z7188 u82 82),(R u1 Z37 1)⟩,⟨Z1088,(R Z5307 u117 117),Z1088,Z1088⟩,⟨Z2042,Z5802,Z2042,Z2042⟩,⟨(R u57 Z2947 57),(R Z6602 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4930 u112 112),(R Z7400 u82 82),(R u7 Z344 7)⟩,⟨Z1358,(R (R Z5433 u32 32) u96 96),Z1358,Z1358⟩,⟨(R (R Z2240 u99 99) u123 123),Z6000,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩,⟨⟨Z606,(R (R Z5066 u84 84) u112 112),(R (R Z7548 u82 82) u99 99),Z606⟩,⟨(R u1 Z1666 1),(R (R Z5588 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2418,Z6194,Z2418,Z2418⟩,⟨Z3534,Z6874,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z5170 u84 84),(R Z7750 u99 99),(R u65 Z856 65)⟩,⟨Z1838,(R (R Z5652 u32 32) u96 96),Z1838,Z1838⟩,⟨Z2679,(R (R Z6396 u82 82) u116 116),Z2679,Z2679⟩,⟨Z3739,(R Z6994 u99 99),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4439 u32 32) u96 96),Z7223,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5349 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2100 57),(R Z5834 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6648 u99 99) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4968,Z7439,(R u12 Z452 12)⟩,⟨(R Z1391 u123 123),Z5479,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2256,Z6042,Z2256,Z2256⟩,⟨Z3380,(R Z6795 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z7590 u99 99),(R Z650 u69 69)⟩,⟨Z1736,(R (R (R Z5604 u32 32) u96 96) u117 117),Z1736,Z1736⟩,⟨Z2472,Z6252,Z2472,Z2472⟩,⟨Z3579,(R Z6894 u99 99),Z3579,Z3579⟩⟩,⟨⟨Z943,(R (R Z5188 u84 84) u117 117),(R Z7789 u116 116),Z943⟩,⟨Z1888,Z5693,Z1888,Z1888⟩,⟨(R u126 Z2809 126),Z6452,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3801,Z7038,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4607 u117 117),(R Z7275 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R Z5378 u117 117),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5856,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3120 u123 123) u128 128),(R Z6712 u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z5005 u112 112),(R Z7473 u99 99),(R Z492 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R (R Z5514 u32 32) u96 96) u112 112),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2295,Z6090,Z2295,Z2295⟩,⟨Z3439,Z6813,Z3439,Z3439⟩⟩,⟨⟨Z689,(R (R (R Z5122 u32 32) u84 84) u96 96),(R Z7625 u116 116),Z689⟩,⟨Z1759,(R (R Z5620 u32 32) u96 96),Z1759,Z1759⟩,⟨(R (R Z2585 u54 54) u58 58),Z6308,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,Z6920,Z3644,Z3644⟩⟩,⟨⟨Z980,Z5223,(R (R Z7821 u99 99) u116 116),Z980⟩,⟨(R (R Z1948 u46 46) u54 54),Z5724,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2840,Z6502,Z2840,Z2840⟩,⟨Z3841,Z7072,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4167 u84 84),Z7134,(R u1 Z16 1)⟩,⟨Z1047,(R Z5278 u112 112),Z1047,Z1047⟩,⟨Z1976,Z5777,Z1976,Z1976⟩,⟨Z2914,(R Z6574 u99 99),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z306 7),(R Z4913 u84 84),Z7337,(R u7 Z306 7)⟩,⟨(R Z1312 u58 58),(R Z5408 u117 117),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2198,Z5972,Z2198,Z2198⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6751,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u12 Z560 12),Z5046,(R Z7517 u82 82),(R u12 Z560 12)⟩,⟨Z1571,Z5565,Z1571,Z1571⟩,⟨(R u126 Z2384 126),Z6152,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3506,Z6858,Z3506,Z3506⟩⟩,⟨⟨Z758,(R (R Z5150 u84 84) u112 112),(R Z7717 u99 99),Z758⟩,⟨Z1826,(R (R Z5640 u32 32) u96 96),Z1826,Z1826⟩,⟨Z2667,(R Z6362 u82 82),Z2667,Z2667⟩,⟨Z3708,Z6965,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4303,Z7194,(R u1 Z41 1)⟩,⟨Z1105,(R Z5320 u112 112),Z1105,Z1105⟩,⟨Z2053,Z5815,Z2053,Z2053⟩,⟨(R u121 Z2952 121),Z6614,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4939 u32 32) u96 96),Z7412,(R u1 Z398 1)⟩,⟨Z1365,(R (R Z5437 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2244,Z6010,Z2244,Z2244⟩,⟨Z3337,Z6781,Z3337,Z3337⟩⟩,⟨⟨(R Z623 u15 15),(R Z5071 u84 84),(R Z7554 u82 82),(R Z623 u15 15)⟩,⟨(R u65 Z1695 65),(R (R Z5592 u32 32) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2439,(R Z6208 u99 99),Z2439,Z2439⟩,⟨Z3548,(R Z6881 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z877,(R (R Z5176 u84 84) u112 112),Z7754,Z877⟩,⟨Z1857,(R Z5665 u112 112),Z1857,Z1857⟩,⟨Z2683,Z6408,Z2683,Z2683⟩,⟨Z3763,(R Z7016 u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z157,(R (R (R Z4455 u32 32) u96 96) u117 117),Z7232,Z157⟩,⟨(R u7 Z1148 7),(R Z5356 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z5841 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6664,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z472,(R (R Z4979 u32 32) u96 96),Z7445,Z472⟩,⟨(R u12 Z1397 12),Z5487,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u12 Z2260 12),Z6052,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,(R (R Z6799 u82 82) u99 99),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z5102 u32 32) u84 84) u96 96),Z7594,Z657⟩,⟨Z1743,(R (R Z5608 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u57 Z2518 57),(R Z6268 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,Z6898,Z3595,Z3595⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5192 u84 84),(R Z7799 u99 99),(R (R Z967 u67 67) u84 84)⟩,⟨Z1902,Z5699,Z1902,Z1902⟩,⟨(R u126 Z2816 126),(R Z6466 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,Z7048,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z267,(R Z4651 u112 112),Z7284,Z267⟩,⟨(R u57 Z1248 57),(R Z5383 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2166,Z5860,Z2166,Z2166⟩,⟨(R u126 Z3197 126),(R Z6717 u82 82),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u79 Z531 79),Z5015,(R Z7486 u116 116),(R u79 Z531 79)⟩,⟨Z1461,(R (R Z5518 u32 32) u96 96),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),Z6104,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z6817,Z3446,Z3446⟩⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5126 u32 32) u84 84) u96 96),(R Z7636 u99 99),(R Z699 u94 94)⟩,⟨Z1763,(R (R Z5624 u32 32) u96 96),Z1763,Z1763⟩,⟨(R (R Z2610 u82 82) u116 116),Z6316,(R (R Z2610 u82 82) u116 116),(R (R Z2610 u82 82) u116 116)⟩,⟨Z3651,(R Z6925 u99 99),Z3651,Z3651⟩⟩,⟨⟨Z984,(R (R Z5237 u32 32) u96 96),(R (R Z7825 u99 99) u116 116),Z984⟩,⟨Z1953,(R (R Z5734 u112 112) u117 117),Z1953,Z1953⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6518,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3862,Z7076,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4201 u32 32) u96 96),(R Z7152 u99 99),(R u65 Z22 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5296 u112 112),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5792 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2928 u128 128),Z6584,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4921,Z7348,(R u7 Z336 7)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5423,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2212,Z5984,Z2212,Z2212⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6756,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z565 12),(R Z5053 u117 117),(R Z7527 u82 82),(R u12 Z565 12)⟩,⟨(R Z1579 u15 15),(R Z5573 u117 117),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R Z2396 u112 112),Z6168,(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3519,(R Z6863 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z811,(R (R Z5158 u84 84) u112 112),(R Z7734 u99 99),Z811⟩,⟨Z1830,(R (R Z5644 u32 32) u96 96),Z1830,Z1830⟩,⟨Z2671,(R Z6372 u82 82),Z2671,Z2671⟩,⟨Z3715,Z6979,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4393 u112 112),Z7198,(R u65 Z62 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5341 u32 32) u96 96),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5819 u112 112) u117 117),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2960 121),Z6628,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4949,Z7420,(R u65 Z422 65)⟩,⟨Z1372,(R (R Z5441 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2248,Z6020,Z2248,Z2248⟩,⟨Z3352,(R Z6786 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z629 79),(R Z5080 u84 84),Z7568,(R u79 Z629 79)⟩,⟨Z1712,(R (R Z5596 u32 32) u96 96),Z1712,Z1712⟩,⟨(R (R Z2448 u103 103) u112 112),Z6224,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3564,Z6886,Z3564,Z3564⟩⟩,⟨⟨Z885,(R Z5180 u84 84),(R Z7761 u116 116),Z885⟩,⟨(R (R Z1867 u99 99) u116 116),Z5678,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2687,Z6416,Z2687,Z2687⟩,⟨Z3780,Z7022,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R Z4499 u117 117),(R Z7246 u116 116),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1203 u32 32),Z5365,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2125 121),(R Z5845 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3033 57),(R Z6682 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z484,(R (R (R Z4984 u32 32) u96 96) u112 112),Z7449,Z484⟩,⟨(R u12 Z1404 12),Z5497,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2271,Z6064,Z2271,Z2271⟩,⟨Z3425,(R (R Z6804 u82 82) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5114 u84 84),Z7602,(R (R Z677 u30 30) u46 46)⟩,⟨Z1750,(R (R Z5612 u32 32) u96 96),Z1750,Z1750⟩,⟨(R u121 Z2547 121),Z6284,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z6903 u82 82),Z3609,Z3609⟩⟩,⟨⟨Z972,(R Z5201 u112 112),Z7808,Z972⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5703 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2826,Z6480,Z2826,Z2826⟩,⟨Z3824,Z7059,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z290,(R Z4679 u117 117),Z7294,Z290⟩,⟨(R u121 Z1270 121),(R Z5390 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2175,Z5866,Z2175,Z2175⟩,⟨(R u126 Z3207 126),Z6733,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z547 12),Z5020,(R Z7495 u82 82),(R u12 Z547 12)⟩,⟨Z1484,Z5530,Z1484,Z1484⟩,⟨Z2326,(R Z6114 u82 82),Z2326,Z2326⟩,⟨Z3456,Z6834,Z3456,Z3456⟩⟩,⟨⟨(R Z704 u94 94),(R Z5132 u84 84),Z7648,(R Z704 u94 94)⟩,⟨Z1788,(R (R (R Z5628 u32 32) u96 96) u117 117),Z1788,Z1788⟩,⟨Z2619,Z6330,Z2619,Z2619⟩,⟨Z3663,Z6936,Z3663,Z3663⟩⟩,⟨⟨Z988,(R (R Z5241 u32 32) u96 96),(R Z7831 u99 99),Z988⟩,⟨Z1961,Z5745,Z1961,Z1961⟩,⟨Z2878,Z6532,Z2878,Z2878⟩,⟨Z3875,(R Z7083 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4111,Z7097,(R u1 Z6 1)⟩,⟨Z996,(R (R Z5246 u32 32) u96 96),(R Z7846 u116 116),Z996⟩,⟨Z1968,Z5755,Z1968,Z1968⟩,⟨Z2888,Z6554,Z2888,Z2888⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4727,(R Z7300 u99 99),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1279 121),(R (R Z5399 u112 112) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2186,Z5954,Z2186,Z2186⟩,⟨(R u64 Z3221 64),Z6740,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u12 Z552 12),Z5034,(R Z7500 u82 82),(R u12 Z552 12)⟩,⟨(R Z1497 u94 94),(R Z5552 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,Z6126,Z2342,Z2342⟩,⟨Z3489,Z6844,Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5138 u84 84),(R Z7676 u116 116),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1819,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1819,Z1819⟩,⟨Z2637,(R Z6344 u116 116),Z2637,Z2637⟩,⟨Z3677,Z6941,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4239 u117 117),Z7164,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1077,(R Z5303 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5799 u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2941 57),(R Z6594 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4927,(R Z7382 u99 99),(R u7 Z341 7)⟩,⟨Z1346,Z5430,Z1346,Z1346⟩,⟨(R (R Z2236 u99 99) u123 123),Z5994,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3321,Z6764,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z572 12),(R Z5061 u84 84),(R (R Z7544 u82 82) u116 116),(R u12 Z572 12)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5582 u117 117),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2412,Z6184,Z2412,Z2412⟩,⟨Z3530,(R Z6868 u99 99),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5165 u84 84) u112 112),Z7743,(R u65 Z851 65)⟩,⟨Z1835,(R (R (R Z5649 u32 32) u96 96) u117 117),Z1835,Z1835⟩,⟨Z2676,(R Z6386 u82 82),Z2676,Z2676⟩,⟨Z3733,(R Z6990 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4427 u32 32) u96 96),(R (R Z7213 u82 82) u116 116),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R (R Z5346 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),(R Z5828 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6638 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4964,Z7431,(R u65 Z431 65)⟩,⟨Z1384,Z5471,Z1384,Z1384⟩,⟨Z2253,Z6032,Z2253,Z2253⟩,⟨Z3373,(R Z6791 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z638 79),(R Z5086 u84 84),(R Z7586 u116 116),(R u79 Z638 79)⟩,⟨Z1729,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1729,Z1729⟩,⟨Z2463,(R Z6240 u82 82),Z2463,Z2463⟩,⟨Z3572,Z6891,Z3572,Z3572⟩⟩,⟨⟨Z940,(R Z5185 u84 84),(R Z7776 u99 99),Z940⟩,⟨Z1876,(R Z5688 u112 112),Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6444 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3795,Z7030,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4575 u117 117),Z7267,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),Z5373,(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5853 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),(R Z6702 u116 116),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4989 u32 32) u96 96),(R Z7469 u99 99),(R Z489 u76 76)⟩,⟨Z1424,(R (R Z5511 u32 32) u96 96),Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u112 112),Z6080,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3433,Z6810,Z3433,Z3433⟩⟩,⟨⟨Z683,(R (R (R Z5119 u32 32) u84 84) u96 96),(R Z7615 u99 99),Z683⟩,⟨Z1756,(R (R Z5617 u32 32) u96 96),Z1756,Z1756⟩,⟨(R (R Z2581 u54 54) u58 58),Z6300,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3633,Z6911,Z3633,Z3633⟩⟩,⟨⟨Z977,(R Z5215 u112 112),(R Z7818 u99 99),Z977⟩,⟨Z1931,Z5711,Z1931,Z1931⟩,⟨Z2833,Z6496,Z2833,Z2833⟩,⟨Z3837,Z7069,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4139 u32 32) u84 84) u96 96),Z7123,(R u1 Z13 1)⟩,⟨Z1041,(R Z5270 u112 112),Z1041,Z1041⟩,⟨Z1973,(R Z5772 u112 112),Z1973,Z1973⟩,⟨(R u64 Z2898 64),Z6568,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4909 u84 84),Z7322,(R u7 Z302 7)⟩,⟨Z1302,Z5405,Z1302,Z1302⟩,⟨Z2191,Z5964,Z2191,Z2191⟩,⟨(R (R Z3259 u123 123) u128 128),Z6748,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),(R Z5040 u112 112),(R (R Z7510 u82 82) u116 116),(R u12 Z556 12)⟩,⟨Z1564,Z5561,Z1564,Z1564⟩,⟨Z2347,Z6136,Z2347,Z2347⟩,⟨Z3501,(R Z6854 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5145 u84 84),Z7704,(R u79 (R u71 Z749 71) 79)⟩,⟨Z1823,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1823,Z1823⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),(R Z6356 u82 82),(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3691,(R Z6953 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4287 u112 112),Z7190,(R u1 Z38 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5311,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,Z5805,Z2044,Z2044⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6604 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4936,(R Z7401 u82 82),Z387⟩,⟨Z1362,(R (R Z5434 u32 32) u96 96),Z1362,Z1362⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6002 u99 99),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3326,(R Z6777 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z609,(R Z5068 u84 84),(R (R (R Z7550 u82 82) u99 99) u116 116),Z609⟩,⟨(R u1 Z1672 1),(R (R Z5589 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2425 u15 15),Z6196,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3545,Z6875,Z3545,Z3545⟩⟩,⟨⟨(R Z859 u82 82),(R (R Z5172 u84 84) u112 112),(R Z7751 u99 99),(R Z859 u82 82)⟩,⟨Z1839,(R Z5656 u112 112),Z1839,Z1839⟩,⟨Z2680,(R Z6400 u82 82),Z2680,Z2680⟩,⟨Z3741,Z6995,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4441 u32 32) u96 96) u112 112),Z7224,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5350 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2102 57),Z5837,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3020 57),(R Z6652 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4971,Z7440,(R u12 Z453 12)⟩,⟨(R Z1393 u123 123),Z5480,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u12 Z2257 12),Z6044,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,(R Z6796 u82 82),Z3382,Z3382⟩⟩,⟨⟨Z652,(R Z5091 u84 84),Z7591,Z652⟩,⟨Z1739,(R (R Z5605 u32 32) u96 96),Z1739,Z1739⟩,⟨Z2507,Z6256,Z2507,Z2507⟩,⟨Z3589,Z6895,Z3589,Z3589⟩⟩,⟨⟨Z958,(R (R Z5189 u84 84) u117 117),(R Z7796 u116 116),Z958⟩,⟨Z1893,Z5695,Z1893,Z1893⟩,⟨(R u126 Z2812 126),Z6456,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3803,(R Z7039 u82 82),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z247,(R Z4633 u117 117),(R Z7277 u99 99),Z247⟩,⟨Z1235,Z5379,Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5857 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6713,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z493,Z5006,(R Z7477 u116 116),Z493⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5515 u32 32) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2310,Z6092,Z2310,Z2310⟩,⟨Z3441,Z6814,Z3441,Z3441⟩⟩,⟨⟨Z691,(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R Z7630 u116 116),Z691⟩,⟨Z1760,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1760,Z1760⟩,⟨(R (R Z2586 u54 54) u58 58),Z6310,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3645,Z6922,Z3645,Z3645⟩⟩,⟨⟨Z981,Z5234,(R Z7822 u99 99),Z981⟩,⟨(R (R Z1949 u46 46) u54 54),Z5727,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,(R Z6506 u99 99),Z2850,Z2850⟩,⟨Z3854,Z7073,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4171 u84 84),(R Z7135 u116 116),(R u1 Z17 1)⟩,⟨Z1049,Z5284,Z1049,Z1049⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2920,(R Z6576 u99 99),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),(R Z4915 u84 84),Z7338,(R u7 Z309 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5413 u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2204,(R Z5974 u82 82),Z2204,Z2204⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6752,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u12 Z562 12),(R Z5047 u117 117),(R Z7518 u82 82),(R u12 Z562 12)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5570 u112 112),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u126 Z2391 126),Z6154,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3509,Z6859,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z771 12),(R Z5151 u84 84),Z7723,(R u12 Z771 12)⟩,⟨Z1827,(R (R Z5641 u32 32) u96 96),Z1827,Z1827⟩,⟨Z2668,(R Z6366 u82 82),Z2668,Z2668⟩,⟨Z3710,Z6966,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4319 u32 32) u96 96),(R Z7195 u99 99),(R u1 Z42 1)⟩,⟨Z1112,(R Z5333 u112 112),Z1112,Z1112⟩,⟨Z2055,Z5816,Z2055,Z2055⟩,⟨(R u121 Z2953 121),Z6618,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4945 u112 112),Z7413,(R u65 Z415 65)⟩,⟨Z1366,(R (R Z5438 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2245,Z6012,Z2245,Z2245⟩,⟨Z3339,Z6783,Z3339,Z3339⟩⟩,⟨⟨(R Z625 u15 15),(R Z5072 u84 84),(R (R Z7559 u82 82) u116 116),(R Z625 u15 15)⟩,⟨(R u65 Z1703 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u79 Z2440 79),Z6212,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3550,(R Z6883 u116 116),Z3550,Z3550⟩⟩,⟨⟨Z879,(R (R Z5177 u84 84) u112 112),Z7755,Z879⟩,⟨Z1859,Z5670,Z1859,Z1859⟩,⟨Z2684,Z6410,Z2684,Z2684⟩,⟨Z3775,(R Z7017 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4459 u32 32) u96 96),(R Z7236 u116 116),(R u12 Z159 12)⟩,⟨(R u7 Z1149 7),(R Z5359 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R Z5842 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3030 57),(R Z6668 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z473,(R (R Z4980 u32 32) u96 96),(R Z7446 u99 99),Z473⟩,⟨Z1398,(R Z5488 u112 112),Z1398,Z1398⟩,⟨(R u12 Z2261 12),Z6056,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,(R Z6801 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z663,(R Z5109 u84 84),(R Z7595 u116 116),Z663⟩,⟨Z1744,(R (R Z5609 u32 32) u96 96),Z1744,Z1744⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z6899 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5195 u32 32) u96 96),(R (R Z7801 u99 99) u116 116),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5700,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u126 Z2818 126),(R Z6468 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3809,(R Z7051 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4659 u112 112) u117 117),(R Z7285 u116 116),Z268⟩,⟨(R u57 Z1251 57),(R Z5386 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2169,Z5861,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z6719,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z535,(R Z5017 u117 117),(R Z7490 u82 82),Z535⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5519 u32 32) u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6108,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3451,Z6818,Z3451,Z3451⟩⟩,⟨⟨(R Z701 u94 94),(R Z5127 u84 84),Z7638,(R Z701 u94 94)⟩,⟨Z1764,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1764,Z1764⟩,⟨(R Z2611 u82 82),Z6320,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3653,Z6926,Z3653,Z3653⟩⟩,⟨⟨Z985,(R (R Z5238 u32 32) u96 96),(R Z7826 u99 99),Z985⟩,⟨Z1954,(R Z5736 u112 112),Z1954,Z1954⟩,⟨(R (R (R Z2875 u87 87) u103 103) u117 117),Z6522,(R (R (R Z2875 u87 87) u103 103) u117 117),(R (R (R Z2875 u87 87) u103 103) u117 117)⟩,⟨Z3864,Z7077,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4203 u32 32) u96 96),(R Z7153 u99 99),(R u65 Z23 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5297 u112 112),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1992 7),Z5794,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6586,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4922,Z7364,(R u7 Z337 7)⟩,⟨(R Z1337 u94 94),(R Z5424 u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2213,Z5986,Z2213,Z2213⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z6757 u99 99),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u12 Z566 12),Z5054,(R (R Z7529 u82 82) u116 116),(R u12 Z566 12)⟩,⟨(R u79 Z1591 79),Z5575,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2401,Z6172,Z2401,Z2401⟩,⟨Z3521,(R Z6864 u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z5159 u84 84),Z7738,(R u1 Z814 1)⟩,⟨Z1831,(R (R Z5645 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2672,(R (R Z6376 u82 82) u99 99),Z2672,Z2672⟩,⟨Z3716,(R Z6980 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4395 u112 112),(R Z7200 u116 116),(R u65 Z63 65)⟩,⟨(R Z1126 u94 94),(R (R Z5342 u32 32) u96 96),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5821 u112 112),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u121 Z2961 121),(R Z6630 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4950,(R Z7421 u116 116),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z5442 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u12 Z2249 12),(R Z6022 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3353,Z6787,Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R Z5081 u84 84) u112 112),Z7574,Z631⟩,⟨Z1720,(R (R Z5597 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2459,(R Z6228 u116 116),Z2459,Z2459⟩,⟨Z3566,(R Z6887 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z887,(R Z5181 u84 84),(R Z7764 u116 116),Z887⟩,⟨(R (R Z1868 u99 99) u116 116),Z5679,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2689,Z6420,Z2689,Z2689⟩,⟨Z3782,Z7024,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4503,Z7252,(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1205,Z5367,Z1205,Z1205⟩,⟨(R u121 Z2126 121),(R Z5846 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3034 57),(R Z6684 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z485,(R (R Z4985 u32 32) u96 96),(R Z7451 u116 116),Z485⟩,⟨(R u12 Z1408 12),Z5501,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2276,Z6068,Z2276,Z2276⟩,⟨Z3427,(R Z6805 u82 82),Z3427,Z3427⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5115 u32 32) u84 84) u96 96),(R Z7603 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1752,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1752,Z1752⟩,⟨(R u121 Z2548 121),(R Z6288 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z6905,Z3610,Z3610⟩⟩,⟨⟨Z973,(R Z5204 u117 117),Z7809,Z973⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5704 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨Z2827,Z6484,Z2827,Z2827⟩,⟨Z3825,Z7060,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z291,Z4683,Z7295,Z291⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,Z5868,Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6734 u82 82),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),(R Z5022 u112 112),(R Z7496 u82 82),(R u12 Z548 12)⟩,⟨Z1485,(R Z5538 u117 117),Z1485,Z1485⟩,⟨Z2330,(R Z6116 u82 82),Z2330,Z2330⟩,⟨Z3458,Z6835,Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5133 u84 84),Z7659,(R u79 (R u71 Z733 71) 79)⟩,⟨Z1789,(R (R Z5629 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2620,Z6332,Z2620,Z2620⟩,⟨Z3666,Z6937,Z3666,Z3666⟩⟩,⟨⟨Z989,(R (R Z5242 u32 32) u96 96),(R (R Z7832 u99 99) u116 116),Z989⟩,⟨Z1962,(R Z5749 u117 117),Z1962,Z1962⟩,⟨Z2884,Z6534,Z2884,Z2884⟩,⟨Z3881,(R Z7084 u82 82),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4121 u84 84),Z7102,(R u1 Z7 1)⟩,⟨Z1023,(R Z5251 u112 112),(R Z7848 u116 116),Z1023⟩,⟨Z1969,Z5759,Z1969,Z1969⟩,⟨(R u64 Z2895 64),Z6558,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4904 u84 84),Z7302,(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 Z1280 121),(R Z5401 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z5956,Z2187,Z2187⟩,⟨Z3231,(R Z6741 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z553 12),Z5035,(R Z7504 u82 82),(R u12 Z553 12)⟩,⟨(R Z1498 u94 94),Z5557,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,Z6130,Z2344,Z2344⟩,⟨Z3491,(R Z6846 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5140 u84 84),(R Z7690 u99 99),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1820,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u117 117),Z1820,Z1820⟩,⟨Z2652,Z6348,Z2652,Z2652⟩,⟨Z3679,Z6943,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z35,Z4243,(R Z7165 u116 116),Z35⟩,⟨Z1079,Z5304,Z1079,Z1079⟩,⟨Z2030,(R Z5800 u112 112),Z2030,Z2030⟩,⟨(R u57 Z2945 57),(R Z6596 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4928,(R Z7390 u116 116),(R u7 Z342 7)⟩,⟨Z1347,(R (R Z5431 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2238 u123 123),Z5996,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3322,Z6767,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z5063 u84 84),(R (R Z7546 u82 82) u99 99),Z599⟩,⟨Z1659,(R Z5583 u117 117),Z1659,Z1659⟩,⟨Z2413,Z6188,Z2413,Z2413⟩,⟨Z3531,Z6869,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z853 65),(R Z5167 u84 84),(R Z7748 u99 99),(R u65 Z853 65)⟩,⟨Z1836,(R (R Z5650 u32 32) u96 96),Z1836,Z1836⟩,⟨Z2677,(R Z6392 u82 82),Z2677,Z2677⟩,⟨Z3737,Z6991,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4431 u32 32) u96 96),Z7217,(R Z87 u82 82)⟩,⟨(R u7 Z1137 7),(R (R Z5347 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),Z5830,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6644 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4966 u32 32) u96 96),Z7436,Z436⟩,⟨(R Z1389 u123 123),(R Z5474 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2254,Z6036,Z2254,Z2254⟩,⟨Z3375,(R Z6793 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z641 79),(R Z5087 u84 84),Z7588,(R u79 Z641 79)⟩,⟨Z1734,(R (R Z5602 u32 32) u96 96),Z1734,Z1734⟩,⟨(R u64 Z2464 64),Z6244,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3574,Z6892,Z3574,Z3574⟩⟩,⟨⟨Z941,(R Z5186 u84 84),(R (R Z7780 u99 99) u116 116),Z941⟩,⟨Z1879,(R Z5691 u112 112),Z1879,Z1879⟩,⟨(R (R Z2743 u54 54) u61 61),Z6448,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3799,(R Z7036 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4579,(R Z7272 u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5375 u112 112),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5854,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R Z6704 u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4990 u32 32) u96 96),(R Z7471 u99 99),(R Z490 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5512 u32 32) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6082,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3434,(R Z6811 u99 99),Z3434,Z3434⟩⟩,⟨⟨Z685,(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112),(R (R Z7616 u99 99) u116 116),Z685⟩,⟨Z1757,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1757,Z1757⟩,⟨(R (R Z2582 u54 54) u58 58),Z6304,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3641,Z6912,Z3641,Z3641⟩⟩,⟨⟨Z978,Z5221,(R Z7819 u99 99),Z978⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨Z2836,Z6498,Z2836,Z2836⟩,⟨Z3839,Z7070,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4147 u84 84),(R Z7126 u116 116),(R u1 Z14 1)⟩,⟨Z1044,Z5275,Z1044,Z1044⟩,⟨Z1974,(R Z5773 u112 112),Z1974,Z1974⟩,⟨Z2907,Z6570,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z303 7),(R Z4911 u84 84),Z7326,(R u7 Z303 7)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5406,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2194,Z5968,Z2194,Z2194⟩,⟨(R (R Z3260 u123 123) u128 128),Z6749,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5041 u112 112),(R Z7512 u82 82),(R u12 Z557 12)⟩,⟨Z1566,(R Z5562 u117 117),Z1566,Z1566⟩,⟨(R u126 Z2380 126),Z6140,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,Z6855,Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5146 u84 84),(R Z7712 u99 99),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1824,(R (R Z5638 u32 32) u96 96),Z1824,Z1824⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),(R Z6358 u82 82),(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3696,(R (R Z6957 u82 82) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4291,Z7191,(R u1 Z39 1)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5312,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,Z5806,Z2047,Z2047⟩,⟨(R u121 Z2950 121),Z6608,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4937,(R Z7407 u82 82),(R u1 Z389 1)⟩,⟨Z1363,(R (R Z5435 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2242,(R Z6004 u99 99),Z2242,Z2242⟩,⟨Z3328,(R Z6779 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z5069 u84 84) u117 117),(R (R Z7551 u82 82) u99 99),(R Z620 u15 15)⟩,⟨(R u65 Z1692 65),(R (R Z5590 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2426 u15 15),Z6200,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3546,(R Z6876 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z868,(R (R (R Z5174 u84 84) u112 112) u117 117),(R (R Z7752 u99 99) u116 116),Z868⟩,⟨Z1844,(R Z5659 u117 117),Z1844,Z1844⟩,⟨Z2681,Z6404,Z2681,Z2681⟩,⟨Z3754,Z6996,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4443 u32 32) u96 96) u112 112),(R Z7225 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5351 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),(R Z5838 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3021 57),Z6656,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4972 u112 112),Z7441,(R u12 Z456 12)⟩,⟨Z1394,Z5483,Z1394,Z1394⟩,⟨(R u12 Z2258 12),(R Z6046 u82 82),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,(R Z6797 u82 82),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z5100 u84 84),Z7592,Z653⟩,⟨Z1740,(R (R Z5606 u32 32) u96 96),Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z6896,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5190 u84 84),(R Z7797 u99 99),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1895,Z5696,Z1895,Z1895⟩,⟨(R u126 Z2813 126),Z6460,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3805,Z7045,Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z262,(R Z4635 u117 117),Z7278,Z262⟩,⟨(R u57 Z1239 57),Z5380,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2163,(R Z5858 u117 117),Z2163,Z2163⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6715,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z503 12),Z5010,(R Z7481 u116 116),(R u12 Z503 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5516 u32 32) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6100,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z6815,Z3443,Z3443⟩⟩,⟨⟨Z693,(R (R (R Z5124 u32 32) u84 84) u96 96),Z7631,Z693⟩,⟨Z1761,(R (R Z5622 u32 32) u96 96),Z1761,Z1761⟩,⟨(R Z2607 u116 116),Z6312,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩,⟨⟨Z982,(R (R Z5235 u32 32) u96 96),(R Z7823 u99 99),Z982⟩,⟨Z1951,(R Z5732 u112 112),Z1951,Z1951⟩,⟨Z2856,(R Z6508 u99 99),Z2856,Z2856⟩,⟨Z3859,Z7074,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4179 u84 84),Z7147,(R u1 Z18 1)⟩,⟨Z1054,(R Z5288 u117 117),Z1054,Z1054⟩,⟨(R u7 Z1984 7),(R Z5789 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6580,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4916 u84 84),Z7340,(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5414 u117 117),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2207,(R Z5976 u82 82),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6754,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z563 12),Z5050,(R (R Z7520 u82 82) u116 116),(R u12 Z563 12)⟩,⟨(R (R Z1577 u15 15) u32 32),(R Z5571 u112 112),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u126 Z2393 126),Z6158,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3512,Z6860,Z3512,Z3512⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5155 u84 84),(R Z7725 u116 116),(R (R Z782 u15 15) u32 32)⟩,⟨Z1828,(R (R Z5642 u32 32) u96 96),Z1828,Z1828⟩,⟨Z2669,(R Z6368 u82 82),Z2669,Z2669⟩,⟨Z3712,(R Z6975 u99 99),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4343 u112 112),Z7196,(R u1 Z44 1)⟩,⟨Z1118,Z5338,Z1118,Z1118⟩,⟨Z2068,(R Z5817 u112 112),Z2068,Z2068⟩,⟨(R u121 Z2958 121),Z6620,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4946,Z7417,(R u65 Z418 65)⟩,⟨Z1369,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1369,Z1369⟩,⟨(R u12 Z2246 12),Z6014,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z6784,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z626 79),(R (R (R Z5075 u32 32) u84 84) u96 96),(R (R Z7564 u82 82) u116 116),(R u79 Z626 79)⟩,⟨(R u65 Z1704 65),(R (R (R Z5594 u32 32) u96 96) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u79 Z2443 79),Z6216,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3551,Z6884,Z3551,Z3551⟩⟩,⟨⟨Z880,(R Z5178 u84 84),(R Z7757 u116 116),Z880⟩,⟨Z1862,Z5672,Z1862,Z1862⟩,⟨Z2685,Z6412,Z2685,Z2685⟩,⟨Z3776,(R Z7018 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4463 u32 32) u96 96),(R Z7241 u99 99),(R u12 Z161 12)⟩,⟨Z1182,Z5360,Z1182,Z1182⟩,⟨(R u121 Z2121 121),(R (R Z5843 u112 112) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3031 57),Z6672,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z476,(R (R Z4981 u32 32) u96 96),Z7447,Z476⟩,⟨(R u12 Z1402 12),(R Z5492 u112 112),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u12 Z2262 12),Z6060,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,(R Z6802 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5110 u84 84),Z7596,(R (R Z675 u30 30) u46 46)⟩,⟨Z1746,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6276,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3606,Z6900,Z3606,Z3606⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5198,(R Z7802 u99 99),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5701,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R Z2821 u117 117),Z6472,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3821,Z7055,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z269,(R Z4663 u112 112),(R Z7288 u116 116),Z269⟩,⟨(R u121 Z1265 121),Z5388,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2171,(R Z5863 u117 117),Z2171,Z2171⟩,⟨(R u126 Z3204 126),Z6720,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u79 Z538 79),Z5018,(R Z7491 u82 82),(R u79 Z538 79)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5520 u32 32) u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2322,Z6110,Z2322,Z2322⟩,⟨Z3454,Z6823,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u94 94),(R Z5128 u84 84),(R Z7641 u116 116),(R Z702 u94 94)⟩,⟨Z1773,(R (R Z5626 u32 32) u96 96),Z1773,Z1773⟩,⟨(R (R Z2612 u82 82) u116 116),(R Z6324 u99 99),(R (R Z2612 u82 82) u116 116),(R (R Z2612 u82 82) u116 116)⟩,⟨Z3658,Z6927,Z3658,Z3658⟩⟩,⟨⟨Z986,(R (R Z5239 u32 32) u96 96),(R (R Z7828 u99 99) u116 116),Z986⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R (R Z2876 u87 87) u103 103),Z6524,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,⟨Z3866,Z7079,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4211,(R (R Z7156 u99 99) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5300,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1993 7),Z5795,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6588,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4924 u32 32) u96 96),(R Z7368 u116 116),(R u7 Z338 7)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5426,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2216,Z5988,Z2216,Z2216⟩,⟨Z3318,Z6759,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z569 12),(R Z5057 u84 84),(R Z7534 u82 82),(R u12 Z569 12)⟩,⟨Z1592,(R Z5577 u117 117),Z1592,Z1592⟩,⟨Z2402,Z6174,Z2402,Z2402⟩,⟨Z3524,(R Z6865 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z817 1),(R Z5160 u84 84),(R Z7739 u116 116),(R u1 Z817 1)⟩,⟨Z1832,(R (R Z5646 u32 32) u96 96),Z1832,Z1832⟩,⟨Z2673,(R Z6380 u82 82),Z2673,Z2673⟩,⟨Z3718,(R Z6985 u99 99),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4405 u117 117),(R Z7203 u82 82),(R u65 Z65 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5343 u32 32) u96 96),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u112 112),(R Z5822 u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112),(R (R (R Z2080 u72 72) u103 103) u112 112)⟩,⟨(R u121 Z2962 121),(R Z6632 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4951,(R Z7427 u99 99),(R u65 Z427 65)⟩,⟨Z1375,(R Z5457 u112 112),Z1375,Z1375⟩,⟨Z2250,(R Z6024 u116 116),Z2250,Z2250⟩,⟨Z3357,Z6788,Z3357,Z3357⟩⟩,⟨⟨Z632,(R Z5082 u84 84),Z7578,Z632⟩,⟨Z1723,(R (R Z5598 u32 32) u96 96),Z1723,Z1723⟩,⟨(R u64 Z2460 64),Z6232,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3568,Z6888,Z3568,Z3568⟩⟩,⟨⟨Z917,(R Z5182 u84 84),(R Z7766 u116 116),Z917⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5680 u112 112),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨Z2690,(R Z6424 u99 99),Z2690,Z2690⟩,⟨Z3783,(R Z7025 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4531,Z7253,(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨(R Z1206 u32 32),(R Z5369 u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2128 121),(R Z5850 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z6688,Z3071,Z3071⟩⟩,⟨⟨Z486,(R (R Z4986 u32 32) u96 96),(R Z7461 u99 99),Z486⟩,⟨Z1409,Z5502,Z1409,Z1409⟩,⟨Z2282,Z6072,Z2282,Z2282⟩,⟨Z3428,Z6807,Z3428,Z3428⟩⟩,⟨⟨Z679,(R (R (R Z5116 u32 32) u84 84) u96 96),Z7606,Z679⟩,⟨Z1753,(R (R Z5614 u32 32) u96 96),Z1753,Z1753⟩,⟨(R Z2556 u117 117),Z6292,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z6906,Z3613,Z3613⟩⟩,⟨⟨Z974,Z5205,(R Z7810 u116 116),Z974⟩,⟨Z1924,Z5705,Z1924,Z1924⟩,⟨Z2828,(R Z6488 u116 116),Z2828,Z2828⟩,⟨Z3830,(R Z7061 u99 99),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z292,(R Z4711 u117 117),Z7297,Z292⟩,⟨(R u121 Z1274 121),Z5395,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z5869 u117 117),Z2180,Z2180⟩,⟨Z3211,Z6735,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z549 12),Z5027,(R Z7497 u82 82),(R u12 Z549 12)⟩,⟨Z1487,Z5540,Z1487,Z1487⟩,⟨Z2332,Z6118,Z2332,Z2332⟩,⟨Z3469,(R Z6837 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5134 u84 84) u117 117),(R Z7667 u99 99),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1790,(R (R Z5630 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2623,Z6334,Z2623,Z2623⟩,⟨Z3671,Z6938,Z3671,Z3671⟩⟩,⟨⟨Z990,(R (R (R Z5243 u32 32) u96 96) u117 117),Z7834,Z990⟩,⟨Z1963,Z5750,Z1963,Z1963⟩,⟨Z2885,Z6538,Z2885,Z2885⟩,⟨Z3885,(R Z7090 u82 82),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32338 ok32338)
