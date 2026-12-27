import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s21788 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1736788) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 5534689831825006821388) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 1148555360443547838)) (node (node (lf 1450129) (lf 136353669906516) (lf 1450129) (lf 1450129)) (node (lf 105565801250972) (lf 6272631656766815633428) (lf 105565801250972) (lf 105565801250972)) (lf 123709890896033) (lf 3195211)) (node (node (lf 121506840682645) (lf 1130514566540247052) (lf 121506840682645) (lf 121506840682645)) (node (lf 126457260597442) (lf 891813892027105312) (lf 126457260597442) (lf 126457260597442)) (lf 131407411962059) (lf 7084324429206577840156)) (node (node (lf 1351717) (lf 1130514568150859812) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 7969885249331675054128) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056403) (lf 125355869110316))) (node (node (node (lf 4630814725) (lf 139652607492186) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 828744804203675660) (lf 106114751783085) (lf 106114751783085)) (lf 9224371956382669815962) (lf 3244303)) (node (node (lf 12013756563) (lf 139653412798566) (lf 12013756563) (lf 12013756563)) (node (lf 35738356162593) (lf 855785094202769428) (lf 35738356162593) (lf 35738356162593)) (lf 15772475619) (lf 3440987)) (node (node (lf 6375596059) (lf 1130525562193559572) (lf 6375596059) (lf 6375596059)) (node (lf 14027399365) (lf 891813892295540772) (lf 14027399365) (lf 14027399365)) (lf 15906676909) (lf 128653330300956)) (node (node (lf 6912598055) (lf 1130500274902138922) (lf 6912598055) (lf 6912598055)) (node (lf 14698569875) (lf 1071965575314260038) (lf 14698569875) (lf 14698569875)) (lf 8523800631) (lf 136350985551916))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 7969732107153134878732) (lf 1499191) (lf 1499191)) (lf 69825498701915) (lf 3162411)) (node (node (lf 100066162565266) (lf 8412724223781565628506) (lf 100066162565266) (lf 100066162565266)) (node (lf 869298094524989600) (lf 828753600967917590) (lf 869298094524989600) (lf 869298094524989600)) (lf 61029808136231) (lf 3441003)) (node (node (lf 53328528777233) (lf 1130491477735243802) (lf 53328528777233) (lf 53328528777233)) (node (lf 129207314800843) (lf 7969903257133114802212) (lf 129207314800843) (lf 129207314800843)) (lf 140203773452463) (lf 125354795368476)) (node (node (lf 95669055742114) (lf 1130525564072607792) (lf 95669055742114) (lf 95669055742114)) (lf 12618104422856315781190) (lf 1121531563521802424) (lf 139650191573046))) (node (node (node (lf 1433759) (lf 8265096218100487585864) (lf 1433759) (lf 1433759)) (node (lf 7010591510958326464662) (lf 7010438369321756573716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1144036915530023070) (lf 3309887)) (node (node (lf 120407194837147) (lf 9150639028225121796196) (lf 120407194837147) (lf 120407194837147)) (node (lf 11953940559313576148996) (lf 6051252716781923729434) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15504023753) (lf 3539321)) (node (node (lf 1008911880453079184) (lf 1130500274231050272) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449862223) (lf 7674701309857208188966) (lf 7449862223) (lf 7449862223)) (lf 1007699) (lf 8634085118581622439964)) (node (node (lf 6936768500368374268044) (lf 1130525565012131902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973385289) (lf 2007229) (lf 8486511180285328752694)))) (node (node (node (node (lf 1204357) (lf 1884262) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 6124985642184786214924) (lf 16040468655) (lf 16040468655)) (lf 52232909905947) (lf 3195139)) (node (node (lf 14027202705) (lf 128657491050586) (lf 14027202705) (lf 14027202705)) (node (lf 11732696719070564040734) (lf 7231862348601457147924) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1013431976714698912) (lf 3211601)) (node (node (lf 8117288054694580748428) (lf 1130488178797658132) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453701) (lf 7969849211738563002400) (lf 44535120453701) (lf 44535120453701)) (lf 9224444023324234498218) (lf 8264916049926136627228)) (node (node (lf 6778363941) (lf 1130534359360454692) (lf 6778363941) (lf 6778363941)) (node (lf 15101206729) (lf 882809992917844030) (lf 15101206729) (lf 15101206729)) (lf 1728691) (lf 105564659515436))) (node (node (node (lf 1613957) (lf 128658162139236) (lf 1613957) (lf 1613957)) (node (lf 12953460909) (lf 7231817308207136849932) (lf 12953460909) (lf 12953460909)) (lf 6241869853) (lf 3408153)) (node (node (lf 237589) (lf 8412697198885266473044) (lf 237589) (lf 237589)) (node (lf 106115691421881) (lf 972878684514615316) (lf 106115691421881) (lf 106115691421881)) (lf 1876069) (lf 3440993)) (node (node (lf 10805829783) (lf 1130493676490096662) (lf 10805829783) (lf 10805829783)) (node (lf 1646789) (lf 1071957877390688292) (lf 1646789) (lf 1646789)) (lf 13503516619794991923246) (lf 8043645193033766928412)) (node (node (lf 126455515504802) (lf 1130512369530224682) (lf 126455515504802) (lf 126455515504802)) (node (lf 12544200349672429731860) (lf 1071975470918910040) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 17114800375) (lf 8486511174787770613804))) (node (node (node (lf 9887652997286160605188) (lf 9371927879724791709760) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11437512784544503578662) (lf 828755799320117260) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 123710025195727) (lf 3211569)) (node (node (lf 100066162565266) (lf 9150621008329054142554) (lf 100066162565266) (lf 100066162565266)) (node (lf 5033746499) (lf 855785094336987158) (lf 5033746499) (lf 5033746499)) (lf 15504007367) (lf 3285391)) (node (node (lf 53330676293649) (lf 1130500273828397082) (lf 53330676293649) (lf 53330676293649)) (node (lf 128657491845314) (lf 8781623046772594769956) (lf 128657491845314) (lf 128657491845314)) (lf 1958065) (lf 139648446742556)) (node (node (lf 128654538793122) (lf 134703463465030) (lf 128654538793122) (lf 128654538793122)) (lf 8120901717) (lf 1007707) (lf 119858981978166))) (node (node (node (lf 1187857) (lf 8486511190180933402696) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 828747003763834900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332689952801) (lf 3522881)) (node (node (lf 119857237680274) (lf 1103463281961631756) (lf 119857237680274) (lf 119857237680274)) (node (lf 125908377182341) (lf 7305631313796454940698) (lf 125908377182341) (lf 125908377182341)) (lf 2040037) (lf 3391869)) (node (node (lf 2885984291) (lf 1130512368859136032) (lf 2885984291) (lf 2885984291)) (node (lf 16040730831) (lf 7969786166841337839658) (lf 16040730831) (lf 16040730831)) (lf 679987) (lf 8634103132980131954716)) (node (node (lf 8707709974640019669132) (lf 1130517868967493702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 8120967257) (lf 1126034063100707004) (lf 9150611981338590085174)))) (node (node (node (node (lf 1597587) (lf 125358553464916) (lf 1597587) (lf 1597587)) (node (lf 12819226791) (lf 7010429357724455305228) (lf 12819226791) (lf 12819226791)) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 7969732111551181389844) (lf 140200551833775) (lf 140200551833775)) (lf 6913040483) (lf 3375445)) (node (node (lf 8117414157133615890572) (lf 1130494775867523092) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1477229061188665412) (lf 828753601907441700) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 7315742821) (lf 100066027552796)) (node (node (lf 125355869642914) (lf 138001058676774) (lf 125355869642914) (lf 125355869642914)) (node (lf 1008921229322158224) (lf 891820490707484740) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007253) (lf 109962706092076))) (node (node (node (lf 11074183301) (lf 139653412798566) (lf 11074183301) (lf 11074183301)) (node (lf 450611) (lf 828750301761896460) (lf 450611) (lf 450611)) (lf 15101305051) (lf 3277083)) (node (node (lf 117108525670533) (lf 9150593983432754987092) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389089) (lf 7969849205141493235732) (lf 106115691389089) (lf 106115691389089)) (lf 1603336999258325028) (lf 3391845)) (node (node (lf 12819095707) (lf 134702523662358) (lf 12819095707) (lf 12819095707)) (node (lf 1777865) (lf 7969849213937586257956) (lf 1777865) (lf 1777865)) (lf 16040943823) (lf 9150449837458353291292)) (node (node (lf 3288653861) (lf 1130525563669954602) (lf 3288653861) (lf 3288653861)) (node (lf 9003002018649834406036) (lf 7969876249829001691198) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783927) (lf 9150638997438796218412))) (node (node (node (lf 85771571798148) (lf 8634103152771341254720) (lf 85771571798148) (lf 85771571798148)) (node (lf 105015777091751) (lf 855785093665898508) (lf 105015777091751) (lf 105015777091751)) (lf 140202833862815) (lf 3424565)) (node (node (lf 5972959253) (lf 8486529217773582450784) (lf 5972959253) (lf 5972959253)) (node (lf 13624729795) (lf 972878684648833046) (lf 13624729795) (lf 13624729795)) (lf 16040911015) (lf 3391859)) (node (node (lf 123708011454623) (lf 1130514567479771162) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465223) (lf 882806693175001126) (lf 5436465223) (lf 5436465223)) (lf 15906513073) (lf 9150539909450900865052)) (node (node (lf 24741897609229) (lf 134704671424600) (lf 24741897609229) (lf 24741897609229)) (lf 794713) (lf 1007725) (lf 136351656640566))) (node (node (node (lf 3288604689) (lf 9371981927318366765128) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 7674539170375017906196) (lf 136352328261814) (lf 136352328261814)) (lf 12986944727638820388896) (lf 3227973)) (node (node (lf 18143888236557) (lf 1130491476795719692) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 828753601236353050) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136354878750920) (lf 3506557)) (node (node (lf 12013838499) (lf 1103500666699710496) (lf 12013838499) (lf 12013838499)) (node (lf 14966972615) (lf 8191327239711350259754) (lf 14966972615) (lf 14966972615)) (lf 2007267) (lf 100067101294636)) (node (node (lf 3288719399) (lf 1130525565817438282) (lf 3288719399) (lf 3288719399)) (lf 136903762026697) (lf 14093884496544902529086) (lf 119859653066816)))) (node (node (node (node (lf 1409392645) (lf 123159932829786) (lf 1409392645) (lf 1409392645)) (node (lf 1450033) (lf 7674512144379207122956) (lf 1450033) (lf 1450033)) (lf 9224371956933029675210) (lf 3244301)) (node (node (lf 14161191059) (lf 128658162139236) (lf 14161191059) (lf 14161191059)) (node (lf 1144019871287656606) (lf 6494019607249497178132) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15504023779) (lf 3359063)) (node (node (lf 4228128799) (lf 1130507970007253012) (lf 4228128799) (lf 4228128799)) (node (lf 14027399367) (lf 7305703376888051138596) (lf 14027399367) (lf 14027399367)) (lf 15906726117) (lf 1277980)) (node (node (lf 125355869642884) (lf 1130517866820010022) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 909835988728627270) (lf 14698586323) (lf 14698586323)) (lf 991351) (lf 123156845821996))) (node (node (node (lf 13422952580) (lf 8265042170506912530496) (lf 13422952580) (lf 13422952580)) (node (lf 20669939748) (lf 7674566187574735667212) (lf 20669939748) (lf 20669939748)) (lf 15101304989) (lf 3309863)) (node (node (lf 954848892909928580) (lf 9150621005030519259220) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 869299194305118384) (lf 828750302432985110) (lf 869299194305118384) (lf 869299194305118384)) (lf 15906676901) (lf 3539301)) (node (node (lf 14966841503) (lf 1130514567211335702) (lf 14966841503) (lf 14966841503)) (node (lf 1486246156383641666) (lf 8191237164420267802660) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 17114718383) (lf 8265042150715703230492)) (node (node (lf 1342130966160048171) (lf 1130507971886301232) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 6376071239) (lf 7969930293024530235454) (lf 6376071239) (lf 6376071239)) (lf 25233924214) (lf 125356540198966))) (node (node (node (lf 1216014783430770704) (lf 123158724870216) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 135802102669463) (lf 1071957875780075532) (lf 135802102669463) (lf 135802102669463)) (lf 1008928926708908190) (lf 3359031)) (node (node (lf 1270031589472165906) (lf 9371981940512506298464) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 15235375299) (lf 7674701301061115166742) (lf 15235375299) (lf 15235375299)) (lf 135805726941383) (lf 3424633)) (node (node (lf 123708011454609) (lf 1130534358689366042) (lf 123708011454609) (lf 123708011454609)) (node (lf 6375989323) (lf 972878685722574886) (lf 6375989323) (lf 6375989323)) (lf 974947) (lf 8634058096983858167836)) (node (node (lf 97318390292621) (lf 1130512370872401982) (lf 97318390292621) (lf 97318390292621)) (lf 53332287332425) (lf 2056413) (lf 9150539923744552026166))) (node (node (node (lf 10805715085) (lf 123159530176596) (lf 10805715085) (lf 10805715085)) (node (lf 16644571321) (lf 7231844334202947633172) (lf 16644571321) (lf 16644571321)) (lf 123710025179345) (lf 3293511)) (node (node (lf 88521223397517) (lf 1130500272888872972) (lf 88521223397517) (lf 88521223397517)) (node (lf 6912811079) (lf 8191093047033168429088) (lf 6912811079) (lf 6912811079)) (lf 61030076801067) (lf 3441023)) (node (node (lf 15235080355) (lf 1130496975964553252) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 972878686393663536) (lf 1712209) (lf 1712209)) (lf 2023651) (lf 109962706092076)) (node (node (lf 4228243499) (lf 1130525566220091472) (lf 4228243499) (lf 4228243499)) (lf 136354476007636) (lf 140204310257855) (lf 139650862661696))))) (node (node (node (node (node (lf 548883) (lf 1785946) (lf 548883) (lf 548883)) (node (lf 11879702699) (lf 5682263784414951669772) (lf 11879702699) (lf 11879702699)) (lf 52233044189259) (lf 1148555359906676926)) (node (node (lf 1712273) (lf 139652204838996) (lf 1712273) (lf 1712273)) (node (lf 1564735) (lf 6493992585651732906004) (lf 1564735) (lf 1564735)) (lf 123709622460577) (lf 3260747)) (node (node (lf 103914654638221) (lf 1130525561656688652) (lf 103914654638221) (lf 103914654638221)) (node (lf 126457663258823) (lf 936849888300892192) (lf 126457663258823) (lf 126457663258823)) (lf 131407411962027) (lf 94568469331996)) (node (node (lf 368677) (lf 1130517866685792292) (lf 368677) (lf 368677)) (node (lf 1513262256791027728) (lf 8781541988576371720240) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2056371) (lf 126455380754476))) (node (node (node (lf 1155205) (lf 128657893703776) (lf 1155205) (lf 1155205)) (node (lf 11879702701) (lf 7010438364923710062604) (lf 11879702701) (lf 11879702701)) (lf 1810525) (lf 3260687)) (node (node (lf 14161240211) (lf 136355146301546) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028272) (lf 882806691967041556) (lf 175926223028272) (lf 175926223028272)) (lf 15772442819) (lf 3277151)) (node (node (lf 4228112407) (lf 1130534358286712852) (lf 4228112407) (lf 4228112407)) (node (lf 14027399365) (lf 936849888569327652) (lf 14027399365) (lf 14027399365)) (lf 1957999) (lf 136349911810076)) (node (node (lf 6912663591) (lf 138001058709546) (lf 6912663591) (lf 6912663591)) (node (lf 981901281160872082) (lf 972888582535184458) (lf 981901281160872082) (lf 981901281160872082)) (lf 974951) (lf 139649520484396))) (node (node (node (lf 9887652997286160605188) (lf 139650862661696) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 34638307680295) (lf 8191093036038052151308) (lf 34638307680295) (lf 34638307680295)) (lf 8523620447) (lf 3195179)) (node (node (lf 10604437650) (lf 8634085152666482901082) (lf 10604437650) (lf 10604437650)) (node (lf 1597507) (lf 7010510428015306260502) (lf 1597507) (lf 1597507)) (lf 13208400242012121219142) (lf 3211631)) (node (node (lf 53330676293661) (lf 1130493676758532122) (lf 53330676293661) (lf 53330676293661)) (node (lf 119860593516738) (lf 7969930278730879074340) (lf 119860593516738) (lf 119860593516738)) (lf 9372022478413690945710) (lf 126454307012636)) (node (node (lf 1053937981860438178) (lf 1130534360165761072) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1777753) (lf 2056315) (lf 9371810780636921724982))) (node (node (node (lf 1695903) (lf 8634031099575349706824) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925158) (lf 7969669061156398088212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3350935)) (node (node (lf 86871888846994) (lf 9371999957110039068772) (lf 86871888846994) (lf 86871888846994)) (node (lf 117111478853827) (lf 828750302701420570) (lf 117111478853827) (lf 117111478853827)) (lf 2040039) (lf 3187075)) (node (node (lf 1008911880453062800) (lf 134702523744288) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027448523) (lf 7969849215037097885734) (lf 14027448523) (lf 14027448523)) (lf 1007667) (lf 9150593952646429409308)) (node (node (lf 8707709976289488486564) (lf 1130534361105285182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8120901717) (lf 1941725) (lf 8634085132875273601078)))) (node (node (node (node (lf 1335429) (lf 1917034) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 6272559594774731063308) (lf 11745452199) (lf 11745452199)) (lf 52232909840411) (lf 3219847)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (node (lf 140200686117047) (lf 7305649324896429572116) (lf 140200686117047) (lf 140200686117047)) (lf 1013431976446263456) (lf 3244369)) (node (node (lf 8117414157133615939732) (lf 1130491477332590612) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 48933166964805) (lf 7969885240535582031904) (lf 48933166964805) (lf 48933166964805)) (lf 9224444023324234301610) (lf 8412490002516081475612)) (node (node (lf 125905692565667) (lf 1130496976098770982) (lf 125905692565667) (lf 125905692565667)) (node (lf 123709085524113) (lf 891817192172601406) (lf 123709085524113) (lf 123709085524113)) (lf 9224480056518695862450) (lf 8265006130714777223212))) (node (node (node (lf 10000375941) (lf 139653278580836) (lf 10000375941) (lf 10000375941)) (node (lf 11879686289) (lf 7305604284502109274124) (lf 11879686289) (lf 11879686289)) (lf 6510321749) (lf 3490073)) (node (node (lf 696341) (lf 9150566961834990714964) (lf 696341) (lf 696341)) (node (lf 106115691421873) (lf 7231979442191768993812) (lf 106115691421873) (lf 106115691421873)) (lf 59930162274341) (lf 3490145)) (node (node (lf 12819112095) (lf 1130494776001740822) (lf 12819112095) (lf 12819112095)) (node (lf 14564335817) (lf 7231979450987862016036) (lf 14564335817) (lf 14564335817)) (lf 110621361574202983892762670) (lf 8412580074508629049372)) (node (node (lf 126456052375714) (lf 1130514568553513002) (lf 126456052375714) (lf 126456052375714)) (node (lf 12544200348022960848916) (lf 1071978769453793374) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 16712130791) (lf 9150593961442522431532))) (node (node (node (lf 95118293082253) (lf 8412724209487914467392) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 7969759128750899150860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140202833862875) (lf 3309873)) (node (node (lf 2214780949) (lf 9371981937213971415130) (lf 2214780949) (lf 2214780949)) (node (lf 5570617411) (lf 882806692101259286) (lf 5570617411) (lf 5570617411)) (lf 15504007335) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 138001058578458) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053962173398212802) (lf 828755801064947750) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040730801) (lf 8412670146501176623132)) (node (node (lf 1417261) (lf 138002266783818) (lf 1417261) (lf 1417261)) (lf 729173) (lf 2089211) (lf 123157516910646))) (node (node (node (lf 2214731789) (lf 9150593976835685220424) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 7010456383720266088468) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332287299617) (lf 3547567)) (node (node (lf 119857371898002) (lf 1130484879725854732) (lf 119857371898002) (lf 119857371898002)) (node (lf 1026937276696404162) (lf 7674566195271317061658) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1876169) (lf 3416479)) (node (node (lf 2886000675) (lf 1130514567882424352) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 891813892698193962) (lf 13893198023) (lf 13893198023)) (lf 13651140118577370775602) (lf 9150611967044938924060)) (node (node (lf 8707709976289488437388) (lf 1130525565549002822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8120901705) (lf 2089087) (lf 9371972910223507357750)))) (node (node (node (node (lf 1597603) (lf 126458065109076) (lf 1597603) (lf 1597603)) (node (lf 16040452263) (lf 7231790286609372577804) (lf 16040452263) (lf 16040452263)) (lf 122610379350219) (lf 3514795)) (node (node (lf 10134659219) (lf 128657893703776) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 8191093040436098662420) (lf 140200551833759) (lf 140200551833759)) (lf 7181475939) (lf 3391829)) (node (node (lf 1302559) (lf 1130496974890811412) (lf 1302559) (lf 1302559)) (node (lf 13490512069) (lf 828755800930730020) (lf 13490512069) (lf 13490512069)) (lf 7315742765) (lf 8264961085922410414108)) (node (node (lf 1026915284114751620) (lf 1130507971215212582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 696403) (lf 972885284000301124) (lf 696403) (lf 696403)) (lf 2023543) (lf 7822320301741961707564))) (node (node (node (lf 13221666949) (lf 136355146301546) (lf 13221666949) (lf 13221666949)) (node (lf 12282388643) (lf 7010483400919983849484) (lf 12282388643) (lf 12282388643)) (lf 14832853205) (lf 3293467)) (node (node (lf 85771907383428) (lf 9371954912317672259668) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691323553) (lf 8191246162823429537812) (lf 106115691323553) (lf 106115691323553)) (lf 1603340847750348836) (lf 3424613)) (node (node (lf 14966579355) (lf 138001058545686) (lf 14966579355) (lf 14966579355)) (node (lf 58829979639883) (lf 7305793448880598712356) (lf 58829979639883) (lf 58829979639883)) (lf 16040943791) (lf 9371810766343270563868)) (node (node (lf 19864616996) (lf 1130534359763107882) (lf 19864616996) (lf 19864616996)) (node (lf 9002984002601856041108) (lf 7674737351848366751806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781943) (lf 105565330604086))) (node (node (node (lf 94567664820356) (lf 9371981922920320254016) (lf 94567664820356) (lf 94567664820356)) (node (lf 105015777091735) (lf 891813890684928012) (lf 105015777091735) (lf 105015777091735)) (lf 140202699612367) (lf 3473717)) (node (node (lf 1261056276323024916) (lf 9150612004428334268512) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14161600707) (lf 1071957876451164182) (lf 14161600707) (lf 14161600707)) (lf 16577781959) (lf 3252619)) (node (node (lf 106113677893777) (lf 1130517866014703642) (lf 106113677893777) (lf 106113677893777)) (node (lf 6376005711) (lf 891813892429758502) (lf 6376005711) (lf 6376005711)) (lf 1712305) (lf 9371900838335818137628)) (node (node (lf 26941055082509) (lf 138003206307928) (lf 26941055082509) (lf 26941055082509)) (lf 8120901705) (lf 893021) (lf 139650191573046))) (node (node (node (lf 5436088337) (lf 9150639012831959007304) (lf 5436088337) (lf 5436088337)) (node (lf 136352328261814) (lf 7969687075554907602964) (lf 136352328261814) (lf 136352328261814)) (lf 123710025212121) (lf 3162439)) (node (node (lf 15944730714125) (lf 1130493675819008012) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276495052932) (lf 828752502127362080) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1925227) (lf 3539325)) (node (node (lf 15235063971) (lf 1103503965234642976) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 8781623050071129653290) (lf 16040714439) (lf 16040714439)) (lf 2007251) (lf 8412535047308448284716)) (node (node (lf 4228259887) (lf 1130534361910591562) (lf 4228259887) (lf 4228259887)) (lf 136904298930377) (lf 14093884496544902398014) (lf 125357211287616)))) (node (node (node (node (lf 2483134469) (lf 125358956118106) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 7969660049559096819724) (lf 4362477613) (lf 4362477613)) (lf 9224371956933029675162) (lf 3326221)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 7969759133148945661972) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15772459235) (lf 3408215)) (node (node (lf 6375612447) (lf 1130514567077117972) (lf 6375612447) (lf 6375612447)) (node (lf 14564270279) (lf 7969786163542802956324) (lf 14564270279) (lf 14564270279)) (lf 15906726061) (lf 119857237147676)) (node (node (lf 3691307043) (lf 1130522264866586662) (lf 3691307043) (lf 3691307043)) (node (lf 14295916739) (lf 936857586492899398) (lf 14295916739) (lf 14295916739)) (lf 8121147447) (lf 125355869110316))) (node (node (node (lf 13422952580) (lf 116561118134336) (lf 13422952580) (lf 13422952580)) (node (lf 20669939732) (lf 7969714092754625363980) (lf 20669939732) (lf 20669939732)) (lf 14832803997) (lf 3408169)) (node (node (lf 116558702747780) (lf 9371981933915436531796) (lf 116558702747780) (lf 116558702747780)) (node (lf 869299194305118368) (lf 828752501456273430) (lf 869299194305118368) (lf 869299194305118368)) (lf 15369543845) (lf 3359079)) (node (node (lf 1318945) (lf 1130517865746268182) (lf 1318945) (lf 1318945)) (node (lf 12175328519692063694914) (lf 7674737337554715590692) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 140203773485287) (lf 116558702215196)) (node (node (lf 1342130966160039970) (lf 1130512369932877872) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 6376071191) (lf 8191327250706466537534) (lf 6376071191) (lf 6376071191)) (lf 206716307161176) (lf 126456051843126))) (node (node (node (lf 1302673) (lf 128656283091016) (lf 1302673) (lf 1302673)) (node (lf 105015642841255) (lf 7969849200743446724620) (lf 105015642841255) (lf 105015642841255)) (lf 1144037465621479582) (lf 3424567)) (node (node (lf 10404368998033204142098) (lf 9150639026026098540640) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1613893) (lf 7969849206241004863510) (lf 1613893) (lf 1613893)) (lf 131407143297191) (lf 3449251)) (node (node (lf 864779649745649808) (lf 1130493677161185312) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 7449731147) (lf 999900283486847014) (lf 7449731147) (lf 7449731147)) (lf 974931) (lf 9371927859933582409756)) (node (node (lf 95119232770189) (lf 1130514569895690302) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769429) (lf 2056381) (lf 8486484158687564480566))) (node (node (node (lf 11879456909) (lf 125358553464916) (lf 11879456909) (lf 11879456909)) (node (lf 12953559213) (lf 7305631310497920057364) (lf 12953559213) (lf 12953559213)) (lf 123710025179297) (lf 3457353)) (node (node (lf 103914654638235) (lf 134702523580428) (lf 103914654638235) (lf 103914654638235)) (node (lf 12027736546106405347394) (lf 828753601639006240) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 61030076604459) (lf 3473791)) (node (node (lf 12013887651) (lf 1130500274499485732) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632502259728) (lf 999900284157935664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023635) (lf 1409068)) (node (node (lf 7449468971) (lf 1130534362313244752) (lf 7449468971) (lf 7449468971)) (lf 136354006204616) (lf 140203773386943) (lf 1638472))))) (node (node (node (node (node (lf 548899) (lf 1835104) (lf 548899) (lf 548899)) (node (lf 11879702695) (lf 5903624713299868942348) (lf 11879702695) (lf 11879702695)) (lf 52233044189211) (lf 9408965512754617893054)) (node (node (lf 11879587985) (lf 123159932829786) (lf 11879587985) (lf 11879587985)) (node (lf 69823350956087) (lf 828752501322055700) (lf 69823350956087) (lf 69823350956087)) (lf 1013431976714764496) (lf 3342667)) (node (node (lf 121506840682637) (lf 1130534357749841932) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457663250626) (lf 972878685319921696) (lf 126457663250626) (lf 126457663250626)) (lf 131407411765419) (lf 7822194192156302082076)) (node (node (lf 6778363941) (lf 1103500666968145956) (lf 6778363941) (lf 6778363941)) (node (lf 14027448521) (lf 8191327243009885143088) (lf 14027448521) (lf 14027448521)) (lf 1859795) (lf 128654404042796))) (node (node (node (lf 1220741) (lf 139653010145376) (lf 1220741) (lf 1220741)) (node (lf 12953460911) (lf 828747003226963980) (lf 12953460911) (lf 12953460911)) (lf 6510321755) (lf 3293455)) (node (node (lf 1220629) (lf 139653681234026) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 891813891221798932) (lf 175926223028256) (lf 175926223028256)) (lf 15772442787) (lf 3318163)) (node (node (lf 6375596055) (lf 1130488178931875862) (lf 6375596055) (lf 6375596055)) (node (lf 14564270277) (lf 972878685588357156) (lf 14564270277) (lf 14564270277)) (lf 69826438324327) (lf 139648446742556)) (node (node (lf 10847144912193109418018) (lf 1130507971483648042) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933972254741) (lf 972891881070067792) (lf 48933972254741) (lf 48933972254741)) (lf 7986798647) (lf 8486484153190006341676))) (node (node (node (lf 1206980094371930116) (lf 8634031095177303195712) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 34638307581975) (lf 828753600296828940) (lf 34638307581975) (lf 34638307581975)) (lf 8523604059) (lf 3260715)) (node (node (lf 12215050386) (lf 9371972930014716657754) (lf 12215050386) (lf 12215050386)) (node (lf 4765294659) (lf 7010555464011580047382) (lf 4765294659) (lf 4765294659)) (lf 13208400238163494748198) (lf 3244399)) (node (node (lf 4362346513) (lf 1130494776270176282) (lf 4362346513) (lf 4362346513)) (node (lf 128656686538946) (lf 8191291207615796346916) (lf 128656686538946) (lf 128656686538946)) (lf 1958125) (lf 128653330300956)) (node (node (lf 128654538801323) (lf 138001461477438) (lf 128654538801323) (lf 128654538801323)) (lf 6510288981) (lf 1040507) (lf 9150485880549023481910))) (node (node (node (lf 1695919) (lf 9150539933640156676168) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925142) (lf 8191029990041315360788) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690018385) (lf 3408193)) (node (node (lf 981871590655615122) (lf 9371999958209550696550) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125908377182403) (lf 7010483408616565243930) (lf 125908377182403) (lf 125908377182403)) (lf 1892553) (lf 3219847)) (node (node (lf 1335331) (lf 138001058627616) (lf 1335331) (lf 1335331)) (node (lf 14027448519) (lf 8191327237512327004198) (lf 14027448519) (lf 14027448519)) (lf 811091) (lf 9371954881531346681884)) (node (node (lf 8707655931444491223180) (lf 1103500669115629636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769417) (lf 1941693) (lf 9150593966940080570422)))) (node (node (node (node (lf 1597573) (lf 2031736) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 6493920523659648335884) (lf 12819226795) (lf 12819226795)) (lf 50033349713947) (lf 3227907)) (node (node (lf 1543675923) (lf 139652607492186) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117039) (lf 7453223277486374420500) (lf 140200686117039) (lf 140200686117039)) (lf 1013430876934635680) (lf 3293521)) (node (node (lf 8117414157133615939724) (lf 1103472078591655956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933703852103) (lf 8781541979780278698016) (lf 48933703852103) (lf 48933703852103)) (lf 9224435015574619766954) (lf 8633850931400998748188)) (node (node (lf 125905692565637) (lf 1130500274633703462) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399313) (lf 936853188446388286) (lf 14027399313) (lf 14027399313)) (lf 2040053) (lf 8412580083304722071596))) (node (node (node (lf 11074117765) (lf 128658296356966) (lf 11074117765) (lf 11074117765)) (node (lf 12953460881) (lf 7674539165976971395084) (lf 12953460881) (lf 12953460881)) (lf 6510321693) (lf 3162395)) (node (node (lf 5704491029) (lf 8412724220483030745172) (lf 5704491029) (lf 5704491029)) (node (lf 106115691421857) (lf 7305766418486741418004) (lf 106115691421857) (lf 106115691421857)) (lf 1603340847750594628) (lf 3514795)) (node (node (lf 14966595743) (lf 1130496975025029142) (lf 14966595743) (lf 14966595743)) (node (lf 14564335817) (lf 7305766427282834440228) (lf 14564335817) (lf 14564335817)) (lf 16040943847) (lf 8486367050803601473564)) (node (node (lf 126456052433063) (lf 1130517867088445482) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311307530437) (lf 7305793463174249873470) (lf 119311307530437) (lf 119311307530437)) (lf 16712130743) (lf 9150611975841031946284))) (node (node (node (lf 95118293049477) (lf 8486511185782886891584) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512780695877238806) (lf 828759097855049740) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123710025195679) (lf 3375413)) (node (node (lf 5972877333) (lf 9150639022727563657306) (lf 5972877333) (lf 5972877333)) (node (lf 13356277955) (lf 891813891356016662) (lf 13356277955) (lf 13356277955)) (lf 16577847527) (lf 3482023)) (node (node (lf 106113677910173) (lf 1130507970409906202) (lf 106113677910173) (lf 106113677910173)) (node (lf 1695823) (lf 828759099599880230) (lf 1695823) (lf 1695823)) (lf 1941713) (lf 8486457122796149047324)) (node (node (lf 26941055131685) (lf 134704134553680) (lf 26941055131685) (lf 26941055131685)) (lf 6510288969) (lf 2056427) (lf 125356540198966))) (node (node (node (lf 3288473613) (lf 9371954905720602493000) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 7231817312605183361044) (lf 136902151184567) (lf 136902151184567)) (lf 12986944728738600517712) (lf 3178821)) (node (node (lf 1286173) (lf 1130485979237498892) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 7969714100451206758426) (lf 954873085387358340) (lf 954873085387358340)) (lf 16711983305) (lf 3441021)) (node (node (lf 11208532131) (lf 1103496268653133856) (lf 11208532131) (lf 11208532131)) (node (lf 14966972619) (lf 972878685991010346) (lf 14966972619) (lf 14966972619)) (lf 2023669) (lf 9371981903129110954012)) (node (node (lf 1433647) (lf 1130534361642156102) (lf 1433647) (lf 1433647)) (lf 123709622493385) (lf 69826438225983) (lf 9371981917422762115126)))) (node (node (node (node (lf 106663500726404) (lf 128657088397396) (lf 106663500726404) (lf 106663500726404)) (node (lf 16040583343) (lf 7305577262904345001996) (lf 16040583343) (lf 16040583343)) (lf 122610245066955) (lf 3178765)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (node (lf 864796144030826654) (lf 828753600833699860) (lf 864796144030826654) (lf 864796144030826654)) (lf 6778806339) (lf 3490133)) (node (node (lf 2214846491) (lf 134702523645972) (lf 2214846491) (lf 2214846491)) (node (lf 13490512069) (lf 7969759141945038684196) (lf 13490512069) (lf 13490512069)) (lf 7315693613) (lf 9150404801462079504412)) (node (node (lf 125355399856260) (lf 1130512369261789222) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107603027) (lf 999906881764573252) (lf 6107603027) (lf 6107603027)) (lf 8523817079) (lf 116559775957036))) (node (node (node (lf 13221798021) (lf 139653681234026) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 7231844329804901122060) (lf 12282388627) (lf 12282388627)) (lf 14832853149) (lf 3178785)) (node (node (lf 116558702747794) (lf 8634103163766457532500) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115557171361) (lf 8191327227616722354196) (lf 106115557171361) (lf 106115557171361)) (lf 15369789637) (lf 3457381)) (node (node (lf 12819095703) (lf 1130507970141470742) (lf 12819095703) (lf 12819095703)) (node (lf 58829979607107) (lf 7674728330355460833316) (lf 58829979607107) (lf 58829979607107)) (lf 17114718439) (lf 109961632350236)) (node (node (lf 1342097980676988962) (lf 134702523875376) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 9003002017000365523092) (lf 7969885257028256448574) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2039929) (lf 1490998))) (node (node (node (lf 94568470126724) (lf 9150639008433912496192) (lf 94568470126724) (lf 94568470126724)) (node (lf 101717107859607) (lf 936849886958714892) (lf 101717107859607) (lf 101717107859607)) (lf 140202699612319) (lf 3506485)) (node (node (lf 153937533730836) (lf 9371972933313251541088) (lf 153937533730836) (lf 153937533730836)) (node (lf 15235342531) (lf 7231979443291280621590) (lf 15235342531) (lf 15235342531)) (lf 15503777959) (lf 3375481)) (node (node (lf 123705863938193) (lf 1130522264061280282) (lf 123705863938193) (lf 123705863938193)) (node (lf 7449747535) (lf 909828290939273254) (lf 7449747535) (lf 7449747535)) (lf 130857723101360) (lf 8265123215508996046876)) (node (node (lf 97318390292645) (lf 134705074077790) (lf 97318390292645) (lf 97318390292645)) (lf 729161) (lf 208915397443676) (lf 8412670160794827784246))) (node (node (node (lf 5436219409) (lf 9372062992111659581512) (lf 5436219409) (lf 5436219409)) (node (lf 16644513974) (lf 828750302298767380) (lf 16644513974) (lf 16644513974)) (lf 123710025212113) (lf 3211591)) (node (node (lf 18143888187405) (lf 1130494775330652172) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026937276696404100) (lf 7453223284083444187168) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 61030211084331) (lf 3359103)) (node (node (lf 11476983971) (lf 1130525562998865952) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 891813893100847152) (lf 16040845519) (lf 16040845519)) (lf 2007219) (lf 9371765739143089799212)) (node (node (lf 7449485359) (lf 1103500669920936016) (lf 7449485359) (lf 7449485359)) (lf 1117015867454554312) (lf 140204310388959) (lf 126456722931776)))) (node (node (node (node (lf 4630618117) (lf 126458467762266) (lf 4630618117) (lf 4630618117)) (node (lf 3288702993) (lf 8191020978444014092300) (lf 3288702993) (lf 3288702993)) (lf 9224371956933029609626) (lf 3162383)) (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (node (lf 1144019320927797406) (lf 7010555462912068419604) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15369789635) (lf 3359067)) (node (node (lf 2080595991) (lf 1103500665894404116) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 855785095276511268) (lf 14564270279) (lf 14564270279)) (lf 1941733) (lf 123155772080156)) (node (node (lf 6912532515) (lf 1130525563401519142) (lf 6912532515) (lf 6912532515)) (node (lf 14295916691) (lf 972886383511928902) (lf 14295916691) (lf 14295916691)) (lf 8523800679) (lf 126455380754476))) (node (node (node (lf 1638532) (lf 126456722931776) (lf 1638532) (lf 1638532)) (node (lf 169328146415636) (lf 828752500785184780) (lf 169328146415636) (lf 169328146415636)) (lf 1826911) (lf 3424553)) (node (node (lf 1237015) (lf 9150639019429028773972) (lf 1237015) (lf 1237015)) (node (lf 869299194305052832) (lf 7010501420816051503126) (lf 869299194305052832) (lf 869299194305052832)) (lf 9003074083391570215076) (lf 3457383)) (node (node (lf 4362346525) (lf 1130525562327777302) (lf 4362346525) (lf 4362346525)) (node (lf 120410416439491) (lf 7969885242734605287460) (lf 120410416439491) (lf 120410416439491)) (lf 140203773485263) (lf 119857237147676)) (node (node (lf 129204361732267) (lf 1130514568956166192) (lf 129204361732267) (lf 129204361732267)) (node (lf 5973270551) (lf 8781623065464292442182) (lf 5973270551) (lf 5973270551)) (lf 25233924184) (lf 128655075131446))) (node (node (node (lf 1433745) (lf 136352864600136) (lf 1433745) (lf 1433745)) (node (lf 105015642742935) (lf 7969885229540465754124) (lf 105015642742935) (lf 105015642742935)) (lf 9371954918371161129118) (lf 3211583)) (node (node (lf 1270064574955225115) (lf 9372063005305799114848) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 55531042054213) (lf 7969885235038023893014) (lf 55531042054213) (lf 55531042054213)) (lf 9076870067985174806694) (lf 3473785)) (node (node (lf 1008894837821505680) (lf 1130494776672829472) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989319) (lf 1071957877524906022) (lf 6375989319) (lf 6375989319)) (lf 974899) (lf 8412724189696705167388)) (node (node (lf 103915460010125) (lf 1130517868430622782) (lf 103915460010125) (lf 103915460010125)) (lf 6510288981) (lf 2007277) (lf 9150566945342316298294))) (node (node (node (lf 14026940557) (lf 126458065109076) (lf 14026940557) (lf 14026940557)) (node (lf 12953559197) (lf 7674566191972782178324) (lf 12953559197) (lf 12953559197)) (lf 123710025113761) (lf 3490121)) (node (node (lf 121506840682651) (lf 138001058463756) (lf 121506840682651) (lf 121506840682651)) (node (lf 113263121064130) (lf 828759099197227040) (lf 113263121064130) (lf 113263121064130)) (lf 109412288176133265261609034) (lf 3539327)) (node (node (lf 15235113123) (lf 134702523777060) (lf 15235113123) (lf 15235113123)) (node (lf 1513254010252492816) (lf 1071957878195994672) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023603) (lf 116559775957036)) (node (node (lf 4228243495) (lf 1103503968992739416) (lf 4228243495) (lf 4228243495)) (lf 136354476007624) (lf 1148555360443678942) (lf 116561655005256))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1867876) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12819243183) (lf 6051198665889813790732) (lf 12819243183) (lf 12819243183)) (lf 51133398212635) (lf 3187075)) (node (node (lf 14027071633) (lf 125358956118106) (lf 14027071633) (lf 14027071633)) (node (lf 11732417495893667069982) (lf 7010501419716539875348) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1013431976714764448) (lf 3178833)) (node (node (lf 6936696433977169445004) (lf 1130485979774369812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1646665) (lf 999900283084193824) (lf 1646665) (lf 1646665)) (lf 9224444023324234498250) (lf 8043555121041219354652)) (node (node (lf 827429) (lf 1130525563267301412) (lf 827429) (lf 827429)) (node (lf 15101206735) (lf 8781623053369664536624) (lf 15101206735) (lf 15101206735)) (lf 1859763) (lf 139649520484396))) (node (node (node (lf 1351813) (lf 126459138850916) (lf 1351813) (lf 1351813)) (node (lf 106114751766673) (lf 7010456379322219577356) (lf 106114751766673) (lf 106114751766673)) (lf 6241869909) (lf 3326223)) (node (node (lf 5704425491) (lf 139654620758136) (lf 5704425491) (lf 5704425491)) (node (lf 175926222913568) (lf 936849887495585812) (lf 175926222913568) (lf 175926222913568)) (lf 8634112179769926238370) (lf 3408225)) (node (node (lf 10805829787) (lf 1130491477466808342) (lf 10805829787) (lf 10805829787)) (node (lf 14564270277) (lf 999900283352629284) (lf 14564270277) (lf 14564270277)) (lf 69826438324303) (lf 105563585773596)) (node (node (lf 100067236438178) (lf 1130511270018580522) (lf 100067236438178) (lf 100067236438178)) (node (lf 12544200349672429731908) (lf 999917876880851032) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 974903) (lf 8412724198492798189612))) (node (node (node (lf 1206988890464952324) (lf 8265123235300205346880) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 65425170161703) (lf 7010510422517748121612) (lf 65425170161703) (lf 65425170161703)) (lf 105785658228184424664121374) (lf 3309867)) (node (node (lf 12215107735) (lf 8634112174264247173210) (lf 12215107735) (lf 12215107735)) (node (lf 5033730115) (lf 8781442895090918227990) (lf 5033730115) (lf 5033730115)) (lf 16040911075) (lf 3260783)) (node (node (lf 6510092321) (lf 1130496975293464602) (lf 6510092321) (lf 6510092321)) (node (lf 128657491869899) (lf 8191327236412815376420) (lf 128657491869899) (lf 128657491869899)) (lf 1958097) (lf 136349911810076)) (node (node (lf 128654404575394) (lf 134703329247300) (lf 128654404575394) (lf 128654404575394)) (lf 5973385289) (lf 1007723) (lf 116560447045686))) (node (node (node (lf 113261375897744) (lf 9371900862525073948744) (lf 113261375897744) (lf 113261375897744)) (node (lf 9076626847213796245654) (lf 6051225691885624573972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018337) (lf 3440961)) (node (node (lf 119857371906203) (lf 9372063008604333998182) (lf 119857371906203) (lf 119857371906203)) (node (lf 125908377215173) (lf 7231844337501482516506) (lf 125908377215173) (lf 125908377215173)) (lf 16711999689) (lf 3375485)) (node (node (lf 2617548835) (lf 1130507970812559392) (lf 2617548835) (lf 2617548835)) (node (lf 14966989007) (lf 828759099868315690) (lf 14966989007) (lf 14966989007)) (lf 811059) (lf 8486529180390187106332)) (node (node (lf 8707709976289488486540) (lf 1130514570432561222) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6510288969) (lf 1810621) (lf 8486529194683838267446)))) (node (node (node (node (lf 1335443) (lf 2080894) (lf 1335443) (lf 1335443)) (node (lf 16040452267) (lf 828743704692031500) (lf 16040452267) (lf 16040452267)) (lf 104576584825608357357961290) (lf 3318163)) (node (node (lf 1812111379) (lf 125359358771296) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117023) (lf 7674584206371291693076) (lf 140200686117023) (lf 140200686117023)) (lf 1859683) (lf 3342673)) (node (node (lf 8117414155484147122316) (lf 1130493676355878932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852101) (lf 8191327234213792120864) (lf 48933703852101) (lf 48933703852101)) (lf 1941613) (lf 9371720694350722990108)) (node (node (lf 94569074278532) (lf 134702523793446) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206673) (lf 972881985465417790) (lf 15101206673) (lf 15101206673)) (lf 2007269) (lf 8633941012189639344172))) (node (node (node (lf 13221601413) (lf 136354877866086) (lf 13221601413) (lf 13221601413)) (node (lf 864788446912544912) (lf 7969687071156861091852) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241820701) (lf 3195163)) (node (node (lf 117108525670547) (lf 8634085149367948017748) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 7674701299961603538964) (lf 106115691389105) (lf 106115691389105)) (lf 1603340847750594596) (lf 3375461)) (node (node (lf 10671579287) (lf 1130500273559961622) (lf 10671579287) (lf 10671579287)) (node (lf 1712329) (lf 7674701308757696561188) (lf 1712329) (lf 1712329)) (lf 17114718443) (lf 8633941003393546321948)) (node (node (lf 1035927981531652258) (lf 1130522265135022122) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9003002018649834406084) (lf 7674728344649111994430) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783975) (lf 9371981911925203976236))) (node (node (node (lf 774704907479523460) (lf 9150593972437638709312) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101717107957911) (lf 7969786150348663422988) (lf 101717107957911) (lf 101717107957911)) (lf 140202833862863) (lf 3391797)) (node (node (lf 5972959255) (lf 9371999951612480929882) (lf 5972959255) (lf 5972959255)) (node (lf 13624713411) (lf 936849887629803542) (lf 13624713411) (lf 13624713411)) (lf 16040911047) (lf 3359091)) (node (node (lf 123705863954589) (lf 1130512368456482842) (lf 123705863954589) (lf 123705863954589)) (node (lf 5436465227) (lf 855785095410728998) (lf 5436465227) (lf 5436465227)) (lf 1941681) (lf 8634031075386093895708)) (node (node (lf 26941055131661) (lf 138002669437008) (lf 26941055131661) (lf 26941055131661)) (lf 8120967257) (lf 2056411) (lf 128655075131446))) (node (node (node (lf 5435957261) (lf 9150620998433449492552) (lf 5435957261) (lf 5435957261)) (node (lf 12886417590) (lf 7305604288900155785236) (lf 12886417590) (lf 12886417590)) (lf 12986944728738600517664) (lf 3195205)) (node (node (lf 18143888236565) (lf 1130488178260787212) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026930679425286276) (lf 7969732114849716273178) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2040009) (lf 3473789)) (node (node (lf 11476967587) (lf 1130517866417356832) (lf 11476967587) (lf 11476967587)) (node (lf 16040714443) (lf 1071957877793341482) (lf 16040714443) (lf 16040714443)) (lf 2056437) (lf 9150638988642703196188)) (node (node (lf 3288719403) (lf 1130517869235929162) (lf 3288719403) (lf 3288719403)) (lf 136904298930389) (lf 14093884496544902529118) (lf 1572928)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715651750) (lf 7453151215494289850380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245001371) (lf 3195149)) (node (node (lf 12013707411) (lf 139653010145376) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656622) (lf 7010510426915794632724) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7181492323) (lf 3539285)) (node (node (lf 2214846487) (lf 138001058529300) (lf 2214846487) (lf 2214846487)) (node (lf 119311039013063) (lf 828759099465662500) (lf 119311039013063) (lf 119311039013063)) (lf 1941739) (lf 105563585773596)) (node (node (lf 1026915284114751620) (lf 1130514568285077542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 745555) (lf 1071964475802632260) (lf 745555) (lf 745555)) (lf 8121147495) (lf 119858310889516))) (node (node (node (lf 1179780) (lf 139654620758136) (lf 1179780) (lf 1179780)) (node (lf 100067571941522) (lf 7305631306099873546252) (lf 100067571941522) (lf 100067571941522)) (lf 15101305045) (lf 3211559)) (node (node (lf 116558232961156) (lf 9150611997831264501844) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115288670369) (lf 6051252714582900473878) (lf 106115288670369) (lf 106115288670369)) (lf 15369789605) (lf 3506533)) (node (node (lf 14966579351) (lf 1130512368188047382) (lf 14966579351) (lf 14966579351)) (node (lf 1486237360290619458) (lf 7969876235535350530084) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 17114718415) (lf 7822320292945868685340)) (node (node (lf 10994736874783114616866) (lf 138001058758704) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 9003002018649834291348) (lf 8781541996272953114686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 206716307161176) (lf 119858981978166))) (node (node (node (lf 647185) (lf 116561655005256) (lf 647185) (lf 647185)) (node (lf 135802102669479) (lf 972878683977744396) (lf 135802102669479) (lf 135802102669479)) (lf 1144037465621479630) (lf 3522869)) (node (node (lf 1269787) (lf 9150621011627589025888) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 7305766419586253045782) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3408249)) (node (node (lf 123708011454621) (lf 1130525562596212762) (lf 123708011454621) (lf 123708011454621)) (node (lf 5302214727) (lf 936849888703545382) (lf 5302214727) (lf 5302214727)) (lf 1007735) (lf 8486484144393913319452)) (node (node (lf 103915728511147) (lf 138004682702958) (lf 103915728511147) (lf 103915728511147)) (lf 991321) (lf 2056429) (lf 8486457137089800208438))) (node (node (node (lf 1187981) (lf 119860995244116) (lf 1187981) (lf 1187981)) (node (lf 136352328261814) (lf 7010483405318030360596) (lf 136352328261814) (lf 136352328261814)) (lf 123710025212065) (lf 3227975)) (node (node (lf 88521223397525) (lf 1130496974353940492) (lf 88521223397525) (lf 88521223397525)) (node (lf 1630279) (lf 7969732118148251156512) (lf 1630279) (lf 1630279)) (lf 59930564976683) (lf 3383707)) (node (node (lf 12013854883) (lf 1130534359092019232) (lf 12013854883) (lf 12013854883)) (node (lf 8781650092566125297862) (lf 936849889374634032) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056439) (lf 105564659515436)) (node (node (lf 3154468903) (lf 1103503968455868496) (lf 3154468903) (lf 3154468903)) (lf 123159866671304) (lf 140204310388927) (lf 128655746220096)))) (node (node (node (node (lf 4630683653) (lf 128657491050586) (lf 4630683653) (lf 4630683653)) (node (lf 11215908654132681342992) (lf 8781316788803793485836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 9224362949183415074970) (lf 3211535)) (node (node (lf 14161207443) (lf 136354877866086) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 7969786154746709934100) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 3391835)) (node (node (lf 4228112411) (lf 972858891627593748) (lf 4228112411) (lf 4228112411)) (node (lf 1646791) (lf 882806693040783396) (lf 1646791) (lf 1646791)) (lf 1941677) (lf 126454307012636)) (node (node (lf 3691372583) (lf 1130534359494672422) (lf 3691372583) (lf 3691372583)) (node (lf 14698569923) (lf 999907981276201030) (lf 14698569923) (lf 14698569923)) (lf 1040503) (lf 128654404042796))) (node (node (node (lf 1638544) (lf 128655746220096) (lf 1638544) (lf 1638544)) (node (lf 20669825044) (lf 7010501415318493364236) (lf 20669825044) (lf 20669825044)) (lf 6510338139) (lf 3457321)) (node (node (lf 450583) (lf 9372062998708729348180) (lf 450583) (lf 450583)) (node (lf 869299194036617376) (lf 7969732112650693017622) (lf 869299194036617376) (lf 869299194036617376)) (lf 1892455) (lf 3359083)) (node (node (lf 6509830173) (lf 1130534358420930582) (lf 6509830173) (lf 6509830173)) (node (lf 129206509461699) (lf 8191246171619522560036) (lf 129206509461699) (lf 129206509461699)) (lf 140203773485231) (lf 123155772080156)) (node (node (lf 129204227498147) (lf 1130517867491098672) (lf 129204227498147) (lf 129204227498147)) (lf 6375923735) (lf 16711884985) (lf 136351656640566))) (node (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 6051207677487115059220) (lf 135802505322647) (lf 135802505322647)) (lf 1144037465621381278) (lf 3277119)) (node (node (lf 1270064574955216914) (lf 9371981942711529554020) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 11953868501719538221060) (lf 8191327228716233981974) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1892581) (lf 3506553)) (node (node (lf 1008911880453079196) (lf 1130496975696117792) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7449731143) (lf 7305766428382346068006) (lf 7449731143) (lf 7449731143)) (lf 1007715) (lf 8486511165991677591580)) (node (node (lf 130303739076749) (lf 1130522266477199422) (lf 130303739076749) (lf 130303739076749)) (lf 66526426865737) (lf 2007261) (lf 9371927874227233570870))) (node (node (node (lf 1319057) (lf 128657088397396) (lf 1319057) (lf 1319057)) (node (lf 12684992669) (lf 7969714097152671875092) (lf 12684992669) (lf 12684992669)) (lf 123709890961569) (lf 3162443)) (node (node (lf 103914386186389) (lf 1130507969470382092) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035941177416278210) (lf 855785095008075808) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 109412288176133265261609002) (lf 6715389547731715719196)) (node (node (lf 8338730055520019054755) (lf 1130507971080994852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513262256791076880) (lf 7969849220534656024624) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2056419) (lf 119858310889516)) (node (node (lf 7449468967) (lf 1130534363252768862) (lf 7449468967) (lf 7449468967)) (lf 1117015867454554312) (lf 1148555360443678910) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p21788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31fc32146418dc61902479c97911e623da65ac5d71967317c2aa4cad804e301a62fc083065e00fa4cdc5cf0b9a26ac60289a8932b05ac26081a492f3074c0e789788c6b009c303c1b112b5047631681f5023a172c656899b026a094c62f8297053a0a7c032820d13160304630894512ba04544ca85db0bb2173c2e685cb0022024c1a589110216265c07784fb0eb20164205861d133a181c22e863508c6052a656c0691959266e08e892b0bae173c2e58cb312ba04ac63982b100ba01942308161133a0eec4cd84830aa932ce06580cf1222266c658c025180d32be0058c6e932b173c2e6835b06be265c6028994995b01b463288f49957018c14e4ca984721aa635485b8994f11844d848f3839a23ca652c02509a5328e4cb84c113cd185e37286168dcf15ac2ea86e70d9d32864f48c9b13f1327e3728642993b055c1604c9b86e2259264cc11501e201640228c978c3a1b8c30a4c958046013a649c0391923176c2ec8023004a043a622c35b06be279a4dbc62100b1268e369867692cb173c2e5846091fb173c2e6835b06be26f460289ba89c330144f5411d89c2321c6348c451346311410885db0b96047416082970536097402d893312ca032c01b8025122d04764db862d09c2311410885cb02560a6c14e825d023a23f2646c02717d9322e03a83550c1d04764998c8b023a01b40e7829f03f632340338c8f869a183a646c5d7010e1552645c94b187231b4644c00902a600da4dbcc45136d31f6012803698d70d8c0334c458422094462581a70c97002c01b44e1842231f40b68c6b0422311463e816d005a06a40b684e08c1f0164312821f0c1e192a642c47d0aa91386270803a98fb084462385db0bae172c0f18c7d053a09446228c7898fb0844623805b0bb6175c0f18c798046014a635c251034d18c63648630988b176c2e5805b00f23112623c5cd02ea0722316c62d190a3192270c4e1032918b66238c8718f225dc2ed85d70c5a07a46358135127e032c63e4c6b988e321c10385cb18d531f64918031181131ae635829a98b7102c63e462d920a311c6438c7912ee01ac62d82070396173c2e685cb03aa07244c4800f0026006c62a895901e2010c30a86070c5a322414d8063027204d41a589ff127e27cc048840b01b532266238c6b190f176c2eb85cd03ce07ac1068c80990b311c2ed85d70b9a172c02d805d0536089c03b81e7190707ac640c16f039119ce371867298ff1b9430f4c7d81b618bc305c60b18f7187c02c4c798256172c1038c7785660a6a623cc4713ad315e02c8c570c6931b62e780e6988f172c6368c4713860abc14d8c7580b608ba639c5cb02560ac414d4c4798d226cc62381cd1312073c4828c71805a31be03b803698ab04c461c4c4798de275c15789c318aa311c2e58191131206c44cf8c6d04a20a72637cc550b960a6c636cc470422081c4cf89c3036206444c44c558b9e173402d8139026a04c409589ff127e31544f98c05077e27b2635c2af13ad31a62e6819898cf01cc4fd46398c1e18e2632c023006d318e12980c098c3173c62c4199841a07120c8c1910016066262fc5cb04a60ac414b4c5d864e00f262dc1130b9e045408b8959127e316604d80ea98af1b8c30e4c5592b225dc62885db0bb2173c2058707021a314e085802b00a5314607680ef01e2248c482802b009d313e2e785cd06ba0d64626c9ed180a27ca625c5cb1893016c02e829c988f13ac621803c988b0b0414d4c438bae15fc2b78027005212f2620c081187f00a401d4bcb979616da61ec2cd060130ee0068013031d0c8e01483229873173c07545f186e2118214cc5950be10a5e14c8061052d30de29a85fe82ef05dc0bc858a8c270ea434a85bb0c261b7a612c595184930d611d86a98dae193e375864e8c231aa430886d90b6d30ce36c86110cce0a8a2d1c5a305f20f02618c3790aa930be2d6858d04da1702616c171002917ce2d085f29857051c15246598dee1962614c5170bd1309e0a182a4984b17142f94c238c22199a610c6f50dee193260fc5cb0b5217fa60ec65501aa18ae309862a8d331bdc34c4c1b894e162a328c6db0ca13066116822500cd305e2a285e8894f003c00884a6982b09f42f44c13841a0702608c5b708da303e36c86db0d5130361e38393074d302e004801105d930260408036980f0cc401e4be185a22f82602c36b05a20d2a601c0930165300602d805f08b12ffe2e58bfd84f617a2359c05f00c60572269c07f0071132617f84c909a6162a0b9c5d50d661b6c376417182e205cc2c54bfb86d60bf25fcc36d06952fde2d4845697eb021c1968038956701fc094815a94cb2ad453283bd15652fce096845897e30d3c1bf4bef80fe04a40ae416380fe00da0afc16300b6057a5f6c32f00752fae2c685a90b812fa62e585cd10692f9e040803a97cb0ca401d4be38dc61a1a5f0c36b06852f7e24085e897bb11d42f44bdb825a057423b85e888b70b3c5ec445788b6018c22b447d825a11f41b3845c8647020c191803897b30d8c1a14bd786ca0c6417e4bd59446033c52d469d881e175434e86e78dee1b9a5e9c20f03892f460ba81c0979f16e42578bcd8dae1ac637586b08be316e42f88bcb8daa2f2637b86f4978f16641eb85ba978b028c0724bc38b3616ea5e0c39b073a00525dfc55d047106be0ba820b035d) (ReplayFast.packedGroup 6 0x19a69ac8ff0c5a2692699c4631a63017c2c18577018e058415b82629a5f030c08f808b01bd34b62e585cd1016203c695c5251011343627d87bc99db0d9c1b889e899b3081403344f593de27ec27d84f48d3b18bc32186811a1913d617b857f0aee173466c899889b7084c26d4005800a1182165c5cb0b9a33b2002c37106ea27b2001c6430c5e000c00282cb01b206ec21484f50d39343608f8d0c99db084c6764d2980ca1182693c36708c134960f981fd1319348e2e785cb1a430dd42304cff933a27fc2bf85770b9a27ac66cc4dd13c71304416462d8406336227cc62d13c510262eb8554880b102c4cb85cb0b9a17b441a84f909ea101420481210b86188c364865f19fe0a2268fc9f30afe15dc2e584dd194620c2412c9ef0bb2172c244896b08d2209268ec90103ce1dde0e787769a3701f40f54d19927e024406f43178c461b2435189a51352257c4d889b30bda111c231846908ce26b44d783170721189e3138058927b24f42058938989b27fc2058c4c9a2b33c468a4d0d866a3432626c5cf0b9a313268bc5cf0b9a27644f08c050816276a4cdc99b081626c268ac9a503f6278a689c1ad045e090414f8286924324f44908903012203cc06c470f8e1e2562688c4fb0675343e2e785cb0bda102c3ad4cf183f233c25f1c46917c533e667c89e1025625d265dccbb0701343627d833889b7172c2e684da866b07e4001800501be0cd40dd4787839a1e1a622cc4513da0d5c4f94d0b93c204dc49a4d098c3a01623bbc2a10eed341e67981f3134934162a489489a07340c0ff82011325340e4cf81fd13c5138627089f09a03173c2e589a5135617b420588ca99ff091c12186e699fb13ec40f4cfb927e173c2bf85770b9a06ec416864309ba1b94602861f12720d6c02c4cf9825a04e44b346d18dd61b442b5495792ae04b44a04ceb8b9e172c6758285104133de2e787f099eb08a415e4cb980c217340b2816b197133ce0fc81ef1371136e26d854299e308044d94cef88d20e02676c4d10a85313e1b08c4e99d7173c3db4ce98d92197a673c1cb045d33961ac8058925f26e4122892e99c7318c3fb46258c4a06d4323c6a50c8d3386485871899ab05bc66a4cdf826e030a66bc11f19ad19c6369867099bb05bc0f34cdb8252030a66cc5cd03b20712192c32507f5335e14380d90cc21a943194c97992e01625f1c05907022f8c30e4cd58b9a07540e34cd3884a0e5c21f841099a310fc46a4c2384360a9a31ecc230c7933362ed85d70b9a24260f581e904060722383c5cd198d0476666811d1212175c012803700ba020c3838554999f00940b14ccd823a2424665c0251811244634786630c35199e16682fc8adf1b64333411d823a252c13c80a50bb215bc2e68581122232fc1d883b507e2310e014803c9223176c2ec810f192231ba08ec94b014a04742ed80a91222250c0c38c43129206c44a2825504a2249415e80cd00fe255465bc331007d310e2ed85d90b9a0adc040810b006e310c3b449119296029465b8910998f05d410581c89223176c663891099931b5c6624cc7814a176c2ec856f0b9a160401a802d076a043c65fc0a901561d3a65dc46308ad322610281a698af16e462ac5d50dae1bac374463f8d9a18fa623c009004604440744be9812a241c61c414b98ae052a495c6c90c45244601b808100fe0af2483c05b18f9205604980c4823b311c08e8925102a255c411c137018d20562e785cd103e11145f4411d988e173408e8c63196a0a0c2ed85cf1222205439080e701d2016c0938009012a0af4493890701ea23b4114804e902b244462385cf0b9a207c5f4811d18c632d414185db0bb2205404a80f718720af4099893d0bda110449f88230a96122240acc47122217642b78581102a0ec44958275197524ae2e785cd103e2fa42e583ef08ae24aa40ac5cd102a244462380ab120d312e1ca83e3084e184a607cc0f08dd311e2e680bf0f79047608e8cbf129a2714625891904de032c62382b712cd312e2e785cd103e2fa404a8c39026611144f04c47991226e208ec5cb052e047462a85cd0bb617644a589090562042c0548720823b176c2eb890f1296331c4a48c4b1286060c0d8811d128a078c1088c469897312c0188036998f172c1578296998b16542dc4c898bb6173c10c8c8905791a7e375869e98ab31546258009006d32de48482b11282032c4928027196d330e2cd85b89913049c0758c8901cd1846308846e8db31b6c36c4cc18c4a016265fc94d122224d265ec389091932ee499891112951a4e3758692997307244d24c638b9a318c5f44cb58b9a1fda631c2850f7931860ab82bc984b276c1ad89e2922304bc63046f58dee1bd4612470f928e13ec4a846ff804e32e231ac36900cd047610c8635023a085463186ff0e0f009465c46ff842a32d463985db0bb2173c2e5810b12220944625829d034e04e4005804f12161c3c38386ff017e24ae222893c922324ac4ae80cb122132d62e5813504a60a72631c219023a085462a8009197124a603b8c94921f025462a490b9216243c47580ef11dd243e07a80f11211242e485894101e623c231accb5042a31cc65c8009004a009c31a8c630362243c06589289973172c2e68037007a017c272854298c704d46314c8f8b9617346478542996f094c6258036996b086465a4c7f80b2)) (q (ReplayFast.packedGroup 6 0x4343ab40398aa615dc00085490afe13742c18039132e27cc65185f104d6182c49c45f193de17642e58129026e25ac24489f108d217b446c40398a9215dc2c1803904d615dc2bf84dd1a5a267c49f82450f6900e6000854900c2173409481370e1e00e468089b089c302040058405863e00ea000c0010b9a080c01cc03903910dde044831986ce019a01cc0810c95001664b8046800315fc2bb85cd00021524001811f1a86276c4c989a509f2326c27d84dd13c62762000c5cf0b9600042a48003080a00e400289db09f2020427d89c50be20ddc23082f785ee173c2e68d1709c20c6401d802500463244485875886ef0dc41bb45f181020adc4f3815a800b160c2bb826b0b9e172c0028997127227cc12287c10bda17c44f8400585ee160c2bb826b0b9e173400287df0f7a207c6a984fb048a267a3dec2f7000a173c2e584610f791f7e2c1857704d60bdc1b883770f7a33f46758d51056e275a3dec40b127a09144ce40058b9e172c2e687b70f7a102c27d800513fd00e620285490aee15fc2e684dd124615dc2a4857f09ba160c000826b0072265c49c89f31946182e12287ba807310142a480030b0615dc000826b19ee00e44b283670c161ed42bb857f09ba17343ef899f09f6318c4c882b70fed1f7e2e68245126e24fc6a989e28c1731143da87df133e2664305895c8fbf05ac1228937124e24ec49f8d53098201cc67d40398b0615dc135870f0072102c6a589fe880b152400185830aee000413585cf0b9626944c5892d1366091420282f70be2173c2e589b1133617b43ef44058afe15dc4d484dd1a7e1eea01cc5cf19d61edc15b80bf1265000665380390a92000c000881d19360bdc0408cf70b9e173420289db12ce345c27c84fb09c20c6464988cb0eb203c447f44e193c2259c2ec85cf0b9a12244ee84691185101664d82f7000627b4626896b09c2313c2f68d51104a101418c8059119601ac4804c4d99360bdc2e785cd06b613ec40f840b0d3a25d4372861f00b201ac039890319420c6446549ed99360bdc04085cf12ee31342e183191926232c38d80f11209170e4ff85d90b85207640e89ed156734bc55949ed8b0615dc6a2481d8aee15fc26e85cd103a248e49189da93cf324401b481d8b9e172c40e89f31a3e17b46ab481d8b9e172c230870f8b96173438784fb106a17b467f470f8bb227fc20585530b8712246b089fa80071c3c08e4001994e00e42a4834d00be33dc2e7857f0aee170c1bb843d19360d9c26e8001132e279c18b89f30982016440e861f0c421b9436980030cee357417d40018aee15242bf803906ee326c26e8367087a33dc2e680011247264c4ec84f9098213ec4164001800213d465040018aee15fc26e834d0b9a000427d869d105a1b9430f805900e62574260896880030d3402f899f12ee05ac03980590c3e1b943178643036a072c62880d90002023c64c8923120a00ac637437786ee0bdc1b289ed13b627c44f985ed104927b62ec8489069a33dc4f689e113fe25d44fc860b80e6182c34e49ed8b9e173420589ed1ac2259c27c846909f6230a6b0c5cf1aa2206423489769a9713ec67f4d45856e098c698cbef018134be6488162994f030c5f7c00902c50c5e4f7807312d500e667b85cf0b9626ac4a380811a9626cc1ad83170072329c02c8d310102251c2ec89b11a02058c01f8c9106320c742428bee994f173c2e586230d921a8c65389ab13660d6c4a389a50bda102c680844708c60f445f789af063a324a01cc9ab13660d6c67b85cf0b9634bc02c80391a6311f46b089ac807302044d585d91362102c68082f706ca27b403788f7004600e418e84851a6134064d9857f0aee26a426e8d3f1a0134be4d9835b0102269431086230da61b2433b86a31a5e35141648d3f05f60c1c01c8d338012030a697c35b0bda102c6998446862f26ac6a589b306b602044a38cf712be34bc18b80591a9f01ac63288f69197008c5f343178b9e172c23086230d921a8c4af89b306b602044c589a5136217b4205844708d2232c18b4d2f92be26ac4d9835b19ee15fc2bb8d2f00b201cc4d68d4f06ce0d9469f89b109ba3402697c9b306b6020431086d30cee34bc4d88d4506ce0b2469f89ad05f6269e1838309187e269a697c61f0dca18bc69789a49a97020410480671356152c4d6834f19ee0dd41b98d4b00b2358603788f71abf008c6374d4b935626a416489471362102c1a78d4a99ef33dc0fc81f7132533de67b89a49abb0c1c01f4d2f881634ba6adc375059535661a6835709b627626abc46113e1354e6a9893e9aab26f44d084fb1385341e26881a899e733cc68389a086ef154c1bb4d5389f624b269fc9b30982262a67bc1fd1315231e4c984f90b9e15fc2bb85cd09ba276426088c69197173c2bf85770b960bdc26084dd119617b469f4ceb99d633da6a6c2a119ed13862e785cd09c123f647e89c299db01641648d4a93db33b46a689ed1aa6354467e4d5393ba0d944ec4d518b9e172c2f6882093db35344fd836513d9353e4d68365135135361b4837313d1352e30f86e50d020cda67ec5cf0b9a27ac4d889ff180a33f44f84d49887a35026a3c2c91a2135164d883711351350e08f812113c135061bc85d9027611a424485cf103134fe4fc89b1011234e269ec687070134ee37286809a73080c0334d378456) (q (ReplayFast.packedGroup 6 0x25fc63888fe81bb020c2ed85d70b9a0cbc646803b0016008c0f581c6809326e44c980dd0092020c0a285cf0b960e2422b4407804e00ea0a2c1b10076009c4bf404986ea26e44b38071022a264c0f885cb0b9a277440e861d0dc618544b2806100b6150c3bf862511fe005c01380f100921d5c4bc40dd8a8e259c4f0840b0bb2173c4ee84890be100e601c80010bae173c2e580dd190a05120edc5cd0eb1052e20684070dcd051606e8039000205144f989f10bda052c0488981137a176c2e585d71356078c3c3414581ba05140a5c5cd00fe024401b800b004633340e3414581ba000441640dd807200042ed85830aee0af406e8145132e26f44b582a10eee27c409b826b0c1224e20a2c0dd00c2176c00082bd007217340a28137029607143ab81db0a4e257430389608a4f072c2c1857704d633ac692811f0a4e0a840388cb50666183a293c5830aee09ac4c6892f0f69052e2c1857704d6176c15e8d250b9a052c293895d12be25dc49382451a19149e675811f054201c465a83331aa6016431186c90cbe149c27d898b0c1309143d94527823e267c1228286829717346aa8ce2828b176c00082bd0072231c304896111fa270c0a289c081bb176c00082bd0072349408f85cf0b9603744cb89bd13e625ac15086370eee27c40a5872908c1052e4de896b00e2176c2ec85cf0b961734480810d0eae03c403287330e5e1174293846302951dde4f985cb0bda1fe231bc9bd12d60a842ed82bd0bae085c06c80770c6e120a06ec001007203743bb86090b9e172c23085d709e91ca62e6806506ce07140e581db191606c44c14609800200e46af85db057a1764086875700ba18242ed85d9021a25dc4ba8d0f18fa242a304c2a10e520d6c0a2860912051ca62e789ff120a102c07887288eef176c15e8d25023e173c2e5898d12c223f44e1814513821ddc011807708c20d9c1b889bf1376207416484c10c421b4c33b803b060e0bea3bbc5cf0b9634a43abc5db0bae173464181c4828b349408f85cf0b96102c2f68849028e0514223805912561a8a06ec0010072175c10b88c701ba01dc31bc06709eb0d9c2aa40dd800200e42ed82bd01ba17642eb81e7021a18dc3bb88c70b9e172c69380010072176c15e80dd0bb2043431b88c70b9e172c230816b1a4a047c1a683710c961b9430f881d09ea27a2325c6430d3a06d40e789048c6f257c47b82a10c1303c438b40dd9a4a172c2e68d55131a268447e89c3106a1fdc2f682850d3a27043728637193626544dd4039800200e42eb85db0b9a083c0e281c902de32bc0f540398002160c2bb803901ba265c3048129025a09ac49c875713e118262e685cb00c601842a1805b0bb60af44b5877f01b103762e685cb0072018c03085430c1204b406e805b0efd037600080dc8c1300e432586088eff008c31246098b0615dc01c88c7026e09ac304477792ba1ddc47a462589ca00ea01cc001007218943ef89ab137a176c2eb81e711862402312c9bd0bb6173c2e582bd12d60a8469084838b9e1fc42e587f9088a27c206cc9ab137a176c2eb8d1c807300042e785cb007223b423e848311e21f7c0008d25023e176c2e785d70b9a079c06c81cf00da1dfc3c2840b0666267402c816b0c4923c604385cf0b9611f42ed85d71382102c04881e312f61dfc0e88c7911f1120e2e785cb08fa26c40438d2f02ba120c4d783bb077224b44d480c300222f5a476c03906d2173c2e58461118d23660f180529197188c02c48c78bb6000415e8d5f108f176c2ec85d703ce043442388c71196102c4ba87771205232e2e787f10efe0a840e788f0918f173c4b088f9138203c4205871a908f173c4d088f712be26c407882a108161ca201cc0010072211c3ef898d1316176c2eb81e711ea230e0e7877a908f00e4000898d0bb6173c2e582bd12ba0a843f8840b1a42267201cc0010072348c416c0dd0fbf008c0b140dd8bb6175c0f380dd0fbe03662ed85d703ce173c47c80d912051f7e2e7877b1006073c20589c081bb176c2eb81e70b9e26844d880d988161e5c4798091804e058a01cc0011a4a176c2e785cb057a00e46908077023e182c0b5881f0c3e1b943178643036a072c64a87df01da037406c80911279207e40e89bf12de27e40388ce4903b0d3c02c807500e625823efc0770bb6176464a810b0c5b024c061460b8bb212242e789a112be26c44d682a1081611a442340398bb617642e785cb021a34842e7860b0816200a000c5cd000201840898039129a25444a281fd0fbe000c4ac8cd50c5a07140e4835b128623bc0e5800b00360014037806b12a6255c4a0812917ea24941dd89548fbf086468247c18bb617642e688ff021a03c43a247bd804e30223dbc06b19311d6627d8ce2807300043ac80388b87102c6a885c28eb3016c18f803e8eaf09142e785cb0f6e11143e0470f891a115a325c05b18c918262ed85d9021a1ed4325824512ba182447a464b924e1824476460b920625d4304c0f10e3117c62348818807300040898549188a340c01c89db132613e44ec8cb9059217c449a80910c1613ec4d28d3519aa25fc00d80070c121b9430f8059077e01ac67c460b8aee264c2a484f913b213042bf84dd0b9a20b22f8c9930a9213e44ec84c10aee15fc26e85db0bb2173c05e81291a16259c20588c709f6269469a862d01e2) (ReplayFast.packedGroup 6 0x8c028410383ca17940f0404f8206013a330c2150529197e09a80c68cbb01f4029465b8a36079a32bc5d50c420a92082c103020a17a2325c1210c49190e0498907018509a6043839084c309842be82688c6f0d4c67742998b8a0a62319c031031d17ce2e285f289ff171c27f44fd8b8e13f2207c5c9081d17be2e285ee8823172420840598b960162317c6db0cb5170637585c0800f1b4c00346258dc63422311c6e30cfd188633586688c3f19ac32b461d8d5a1aaa307c6ad0d291836356867c8c171b3435e46098d9a19ea303c6cd0d69143637b850c8c0b1bdc35f46038dee1aea300c6630d1d17fe35286ca8bfb1b2435145f18dca19ba2eac6f30ba9170e37885d48b831ba42ea456b8dde1752293c6ed0ba91436367856a800f1834003450b8b92334a284c5cb186d141e2e6850889f3172c30244e18b96180a26dc5cb0bfd12f62e585fc8907172c30043b18b220ec220dc5cf083510862e6850c883b173c20e441f8b9e107a20cc5cf083110362c784bc876f16441db43b38b220eca1d7c591075d0ed62c883b48813173428543358b9a141a199c58d0b810b2e2e78420850f0b445fd41db804e2f9a0dcc083191905162518014821309ec0f141078212179c0834123825234c2060c68706fd01662978602800b179c15c40038cc61a12000c0010b9e000c0938bef01d5000e0008be9000a176c2ec803718de016c0014049801e30e4005803980b600da002c0250bb617642e78c4680070444636400180021c1c01c8951000601244a7835700b205144a4894d129601fc383894703f2024401b89430012005c01181cd018223bc492806d024600120a2c707129a250408c894703f2252403882a104261bfc4a482130e0e251c4a181cd09a2323a02cc03900021c1c2a4800280730514000803900b226e403f8707134a176c2eb8091006e25fc0f18025004632440e68919059623fa0a2c335007200042c185770372076c5598265050e05144eb42878426160c2bb826509a206b20edc07f0bb200fc01b8c9102be056c13c83f3025a0cbc24241b9807201fc19a80010e0e076c679811f0bb6175c14f82b9012200fc01b81e300160024012802319221024060848304820a1c330865d0d4a1b9431981b9137a246c19989008373173c2e5840d08fa06e434e89c3131205a4325448384ea139c0d5440d823e24842058d511a310306094825501811026000803900fe00dc00582131a0d0cd601c80010e0e076c03f89a10bb6175c048803703c600940118c91122623dc199c8f3059703cc38141db80720164000414583b6272a02cc085040a016400581a909ca00fa06cc12900cd016604280368073000438385db0bae173401c80d913b626e44d2805909f213ec0a28083065e00ec0128027004632440f188f312161c320a2c0d913b6000401c840900b335644b38115137201c43838cf30092276402c861f0dca1a0416482cb06ea278408ec40b066d03662ed8039057a000438385cb0b9a04744de896b01b20a8401180770ff21fdc2418d5b13e6149431287f4823b04740a2831781062fb217bc16d032906e61a7835b13f5047601c811d0811059602d805f08c104762a3811c828b00940118c9119c1047600082130072176c15e811f0e0e33cc2eb82cb00be0dd4423860b0046207c30f86210dca1b4c31786430cee0cd408e81a902da236208ec049097e0474183803a823b047417d89eb13d225a42058d488073154c01c89db00021c1c4d2854909f213ec04089670bb217344ee87c1004600ec19889df091a11ac44940398aa600e404080010a9227cc38389ab023e345410289ef062e0d5402c81450102081430f86230dca1b24321865f036a0bdc67341458e0e26ac0b281690352260401386248073152401c8001028a06e42a9805701021c1c68a82050bb2173c2e5833309f61a7437286c30a5212fc0d4800b00760cc4387433398ce25da0dcc0810e0e353c4af41458aa6000438380390a92020408f8d15028a06e41998371080a0c7c26a800d05fd0cce622805883730204102861f0c461b9436486430cbe0bdc11781cb037206d40b281690352189401384fb13110bde040811f040a0a7c11482871a260904312800b191105163838d15040a26cc4d6835b028a26a427084d50351051604085cf0b96016430e86e30d0e32ec38389a6823b0d5c1a789e8807300043838d430072276c4d2896713c202041ac840b023a13e468a84fb05ee27646a386810dca187c02c806b18ca23fa08ec9e112ce152c6a089dc807300e44f8811d13e617b42a98824823b27c44b585d90b9e152c24489ef104a11a42228818807300042a48d430e0e1ef42a9811d0b8625d4039834f007104762e189f8807317642448cf10072170c4ff89b109f605a406ecc7f037501261b984da8073173c4c3895b081617c2000c049007200044a28949012206c44a14049807225144a88001129a34944a485db057a250406e8049081103764a68945023a03741998d4c81bb01c408c80590c461b2432f82a10b9a183c0e580dd17a6251a06ec1cf050e23bc0d180770efe1fd2024c083036232344a14039800200e40248993137202440d8897e809300e400089db12ce04540248c251372259c038899303e2016430f86e50c8613e4204814501ba26920a2c1f102d613ec0db81cd039e)))) (q (q (ReplayFast.packedGroup 6 0x2ddc57e846916f51a864e286d6881f0e5420785950d41184e1c9861298bb00340ca4c558ada17a2628c36f0aa9313e11381ea989b01840b04c4785f2130a606c2dd1819184e05686128adf15bc61346138b32184a34bc6970c3e2522622c6d9198930e60938066986f17046644c35927a08fa4b9c5a9090525c64b8846508d625ca612c7df07512fee2e285950ded2fd62cc86f692e325c423489fc97df09c44e849818872260206ec11f01b9010e038804297db01fc01f428983f20a224a3c127128d011e00d8046932704844c9404580de0112491c20712452fa60fc81b48c6f01cc31b4be786b634425f2c3571a8d28de1a78a3693d700644f549a5813626925e8c2850be5231e21588c6880b02042024a2f8b9e03a400885cd01ce018c1a5813100011f0628c87c08997132c5174bcb84162f425e0c347068a0e6416783b495db01940e24ae986ea083c0334ae582ae25a24a1c0ab12852ace145899494ef061428a88d894eb08140d64a6b801e00240ca404f80f2013a534c16d0355297e03e8c9488bb0dd409c85fb08b9262e0b5898a93db109c217873c925f27b44978aec949310dc1d841e180ee078251dc399083527ee2ca89fa946f0b1c19b499b899e266a519c07f196d0b5614d82d505291c2e0c181870e15251e07e894701c90bd621c82f4945f15e42b8857f0b0a05dc10281a88be30d44162830f003a01bc1e583d105be17c41bd4a2d87960f441eb88b09457020465b4a27807e00f402f800d05f9010e07a804293ff109c1ca83a693f72f2c2f749f9986616f22e1c5c308e127ce20b80e493e3063c20649ef8b2216341fa49ed81ea03bc517404383a6010a4f5c0f500d601124f4c585076918362db860d0621011e0e9804693cf1b742de49e381f201424f0c5990b75277e61a85b893bb31cc00049db8a2a062411f894d09651bd637a8cc48183189406049d98a0a07224ebc55d0475272e2498511095d183630686de938b193c11f49c393862ba40798a36938703d40778a2a905b163c41649c18b2a17ba4dfc2c9066d26f636b89bb8c9e08e24dcc27b04520b024d9c52117fd26c629085e8935f0abc2a48c1e935b253411c46fd850a17cc15186210df926ae22c8482935310d42f449a789d206520bfc5850b1205fa4d2c12f0185268621d83ae9313008c4c4499f805231724cec00d00262f041d9499b86e60bfa4ccc05f00ba17ec2a14997859e0d0a4cac5b109b5264e20580de931b0b642c5498b83ee06924c4c0770075261e174803108191ca639485bc930703fc05d498184fe0434373897f812a03aa4bdc36f0a020b641a24979815202ac3a5497795162a441de8a5e92eb14d44b7c5af097925ae012803c9283124c256455b8ab615744a04969887212224b3c5b10516120a4b2c5e518c1258609588f8881f1094220840e8a1316bc284495f83a629224aec2370b15256e2e1846e92b313bc1fb470f8b321c3a4abc6d70b71255622c84e092a729d453480f1141d254611d861f0dc216ea4a7c4af129b181c329494b846202a411d4949846208ea4a3c43102b9251624984ae92870e4c1e583a892830ea449fc23b127b187c34b44c7898e162a49ac56b0c0e12b2499c935126629dc0798a32926b24d457244118882104249dc0f501de28b249cc5e7058124de2978554926b29ac07a8a26926703bc0788a10925f03cc51d492d841605d40d4492b840a2492493c17b02fa162a492c16d0351076603d81d900a5248e04289218256019a48dc085123304b4033491386e60c0a485c20303aa24160b781c0920704ac10382b305291bd637a86d4920309bc19948ff806202da47ec2070529170e30e85c291f3083403341b783de05a40e681b691ef019402f81a911eb002c01d48f3825e026c06448f18262083414a48ef85821a8c24648ed827611ba46cc491095d231e1c983c50751230e21b85e8909310dc1d740bb812a038a05ac0bb001202d2423c399075d20b628e85e8904b163417ac27f0a3e17a2175c2eb001a0bd240fc42508dd2076219839907611fe61cc83b48d431a843f8c6d90b711f7e2b4823a8c270f2430947c189360cd23d9c15705751e1e2ca85ba8be317c4344477f893e127400a4777873210623acc57b08311d5e1118d368e6714e429b8067029e0e3c244472f8a72019a394c56f0549053e0aa814f00cd1c3e1e486f68e1b17542ab85ba8e0f08a42aa46ff8a5e136a37bcc550b751bce1b3838f00cd1bc603c80668ddf00240c7402f805e0142376c12d010e0c62375c58f03291ba625083348dcf10e408846e581021b8e0148be48db7025409380f701c51b4e037801d008d028e07180e701461062367c32d007d0516252814489b3100422c44d789ae13642c546cd887617a216ac5b109790b4e16a82d30b1503760fc80dc82c7058c0948d328d9714dc25e46c986a61892361c241018d1afe27482788d7b14f425e46858a2e1a1235dc135040e0abc12982948d6b145c29784088d5b01840ad46ab80ca0e42352c13905291a8e103813906ed1a76235837a8d2b0dc4182468f86e20c0a342c49b08411a0628b84208cff0dc417e467d80f2056a0efc54d0bd107760ef81dd0bd119ee27481908cef004c17746638cc60a52337c5fb052d19ae0168050832f05c40cb4669804e00da331c2150979079616282fa83c3) (q (ReplayFast.packedGroup 6 0x9f466b84350e0e108c06b8b091976363a584c51d04fa335c21a870708461f046c740d78a3a262413e8cd7086a1c1c26f80d7197634ac01f40d781ae14744c4827d19ae10d4383842309be03b43e0889507fe2c243d081830df22d22584c2411a7e0a0c15e8457161134fe37a8d37888234fa584c29f044a0abc2a981c516120e545b840d78a3a262413e8cd7086a1c1c26f80d71976152415e8b73042a32aa65dc51d093635fc657c00b002632ba06bc51d131209f466b84350e0e108c3e08895084610d44068d3717f6035c6988cbb020d22566cb88949a6f20346628bfb0dae34c469b84108e0f147438389f10936366c6578343001601940e04d9b8936147428384210a6236664f8834299af08a40f5486d84ea26e23d5c8db0f5635aa431c22903c60af43c9c20d03910f661ec879310c621b21cac70d1b2e331436b869f0b2a07e437b8d310822156c66b83948f57060c3d54d978f322fea6cac2d70685347e21d8d1e9b2716042f44d91842206a25b9c2150a852dc65b985ed16e1363e3868d8d9a2a2fd44534d8b893614743e0842102de35fa431c8630a261fc2455c397072622aa6c4c0e10835237646e858a9b0f099c6c2c09f0b15360e69585549b031b5c3278bc89aff108429981c091bb08cc46e4d4f8f0614943c24d2b80ba017c2a147938f2621b246ec235002922ce1b383909163084c0d4486d9166353c458486787221552417cd2b10151be64198525105d0f661ec86f910cd0f6643a88bf07b2237237cc3df07b621b2317c62f0df135f604b80990b1535ee11a82629af305ac06e48d78346235a6bbc04b021935d60a7806700962602692c2791a4935ce28d827f0b9a311621c85e8938331144e04d718096079a6b7c27f0096089c0f34d6d873e0d12432c3cb10c91e4e1e483d30f25218e1e483d310c505ce16e817290cb0f544324d05831234126b5cb15168213ec5a44d69890a1234227814e8f93109c3e44d67884e22226b2c88b084e2202565c5bf1595358e22784e08e6710e439984bc9ac310ec1d84d5d888211ba661c61f0dc2330a6adc3db10fd356614182b899af023c66b4bcd98320b024d6c9ad095d279e4f384ae928b14444a247b18a2a14443d8491192220dea4f3c60713cd25162db8bcd12891a6634c86d4999b14e460c8d1100cd30864b98ccd08b108ee118823a97a32f446108cc889ff124c27f4cd3830e334a0b9c5c702e5355e03f81109aab083c60f4d53847e35463278628999b307c1ba8972913333343ca479b8f362262169c2d30609353e1f388649a9b018c1c84d4b80ca083c4aa4d49813e031227ec36d068d100e20184fc9a8f051c4ad4d458b92171c4444d43801e004c1d1493f815624fa6a0c36d068934fe2088bfa99cb0f8c6724d378d3e0e52677c43d0905339e6738cee9a6b166c62b4d3190fe144c3ca42ed8016004c17648cf87b6225a386c5c7119d1576386861f0aba08e2208c8890a261e5a1cac39508211e6644985130f3134a62b1823891670f74694486791660f944334d2f87d222ca696c2310b360922694c3c710d5349606182609a470db41b78cd49a3f0ff41d74bf386ea2fca584cb09177211a45dd48cd8b92171c466470d8dc21c322aec5630aba1bda68ec4250f91346603284589a2f0b3c1a24d15914a144c3d14d139146144c3d04d1182a60af2687c3c3076d2f260c18238880733143f886d51792100c2ce4d0d88860f3c4fd48cf8b8a17244674d0b83063322684c2cf069134166628d03979e1b5c2b389ba935b15744d64d018d4216f267fc425110d33f627583fc99f708bc2aa46c180f6155227ec6c109f932d628e8cb499f316542cb88a08987125c2614ce38a22338a67bc88f085a1d02679c433073200d401883b493e314744f84cef99de21da383c51d068e0d241b1836f0e0e27c2678c51f0e0d30ce61985b899df109443c4ceb884e221a0b9c17312812efe30f8bbe8bdf0f6416e83a68b3b14942ce85ee99cf109c215888499cb02ac2ad4ce38a261e32670c0a91389311e0d88a0889870be41e985bb0dba182c26145a58922165c5e7450d846216942864bc3892e149462346978d2e231a4ebc9d7129126f64de8bc2927f24fc4a14cd58b5212f2669c23119a6194c11c4cd38926181c2574cb593e232d202ac02d00a933360c48cc9846208e24c6c2d7131932d665a83448f3714443cd49f1802600344f84cb580ca017c65a44fd892e149427e4c31843230c244cc8990a2a1e7a3cdc5130f3532ee052855a997315ec20d4cb5845e31424f8c2d9059e27c2657c40d09d60bb2653c3db194702b42ad4ca18286195a61bc3630909156e2ad8c36993714443a04c998b2e16e2628c36318a1324e0c388d8991f0d8c1a24c8d8b62120a3efc7df0755322e1e288d299132ee45da83091761321628885c08da30e543684c7f830e31e62e384930a2205cc25749bd846226f2639c6a10b7531c609f872a98df003c00881c900ca0d2a631c06100c6318a636c00f01d5319e47f80eb021d08f6118823c847702ac11d4c4b8156312a4abc7570aa91b462e384970b2e1b444ab4c658b5e1372631c1c900260d2a622cc450df13186097809b01c930de2dd86d7184b193c3498c2493af24f41d447f18b8a30da360c5950fe21b02328c5c10a4e1b5c32889d70b712dee326823895fb) (ReplayFast.packedGroup 6 0x1cda6d9c081007d29be2098db287530e4c1e483a8925f24bc5374ddb87da32f26ecc439103129261f68a48994307440e78a82946310b465049c3938628c26ebc9a305f51a860c386a1198937560098011046d374e21d827d1281334e2888cd29ba3174c6e148198b9617a238dcdd1103210b438d4dd188521c76212871c937701fc20345679376159c2584dcf830e22da354c59b0d5233223d3c18703061e9a6e6c567047127de4e685f1139126b62c78591030e22b24b6c515135919ce0ab848688cf0f0c4b8846712d919b6339866c88cf119c23589f68ea302ac3a84dcb809607aa6e4c5910d9b09fc3664dc785ae10541a54dc584c6099c09a8d87018526b60c489ac84b7162c26e817704b519de005867684b7084412d81a69b87061c4d64dc180fe0572622c375188936fe1ba836d0dd134162ca85151a092b9e2c885cf086617a2351ccd50d46307a571c5e30bce079a42cc02310b1295e2508a56944b2b9c5718a24805700ac32e4dbd812a026420d4dbb88760ed26dcc52d0dd1042e2f085df02152b9e07a8a2494f7083c0e44a7986ca0c0a539cbfb090528d621785c0945328a407980ef146928a651480f515cd28c65188a1494df286c53980f114fd29b653680f114f128c653d80f114dd289651880ef14492b8e0798ae28ee7061c0c1877284af06b40d4825702ed35f66be80b29b6f09f40864db5924e07026c0c3d30b3236042db4db386da265a0bac1751a0d36c620080e49b5f249c6094dad81c636a60048da89b57143c37b4da980220bba6d3c0cb141d1d7e5a9824517151b3e04186ce8e5b1d7c0a3872c82c301fc09481608e271c4c0d1875e841705d410581a6980700946014da5804a02da6d1c07f02c136861b582d10609132e265892b08191a76186869c9b3f0b3c6a04d3f8a3234fa295c3610a55042628f81089b3b10c4225841a9a07084c0d64c37889230dc20c49ad9a0615644d64d039a0616e26cdc0ad085e156a40fc43f103d36662c2841b083e0b646a04d9786da0d0a6c7cc510a620cd237dc60b0df533d613d8cf49b1b049c0714c77825631da6c5c083063304e418c4d5980fe12320bec1c5038205f419a4d4d855a17a269fc49b0a0d34de2978506947710cc51d493d851609d2463c93d118d33be1418cee854f01d41534d138a0a0d1265dc46d06f233c2657c0ad1291305621d8c14990f09f407149e993d21032021c01900850a2608f828894af145c52b44ff8a2213fa4a0c5cb105920d62888940808f01b402345c58b8a20d2423c433108d052e2e4814a98eb009c6164c6f844e08840334b9788622e5a636c5a9097a08544b94c67804a00ea2a0c5af0a82136a631c4510911316e0ac8bfa92a302a44a8472f8a6e1cba627c53909c1313622786ca988b082448d4bfb851e0a340334bcb82b20af25cbc44b09112dc60a1842d08dd2da60258c4e96cf141c5e584dc9627102c4df485980ee014a373c27d02ae1b9a42bc857085621620c6c399073a03aa024c04904fe26245b3818d16252d9e024827f1312147425d8b498dca07aa5a0c05d18992c6e09380ea80030d1c0004b15893e292a589c51d03d207ac2068223093e126c0e44b098a661c1c2aa4049901a0f5c024880e81ff0e6420f80ff0769012640680490b2a16ec36e863f0ef61fbc10d818303652bbe191855486230be418848358b8e20d2410c5c910412bb6289880a94af14b42834a4f85d200f22e1cd9b1216170a525c51d195d2906047855492bf2d9c4af8b1293f731b40e0490f97122e542f68b9691ff23fc5b48a4f03a22c6a47fc8ff039a074c52548ff9482073c58a48958a3a31443c34471885611c23d5c0270079030623480c08407080c0e2478793e20d12047c065011d1c1e10182090a0d1bbe10181c087b3016c6a6421d964a295c0e98b788203018463a408f80be08ba024c9890a3a163c13e808f0872055c622810d022201244878cf4811f09f44c4851d011e04040c68cd68203147421d821d0091011600e80448093163c13e85e90afe0404024840c811f09f44c4851d0b1e023c1ec85e90b9a173c3778229190e079c0008c6318de319a377c091009118ce0b781c6809309f40868111009218ca2e1cd8b0b8636621ecc3d90122023a2e1c51d0a6231443e043d9811e0f640c6c18d0079127602e806510cd11f628e849b0a92141a208c13101d50f66047839511fe023c1ca84351312041c075805b080d0e5600786ee811f09f44c4851d0b1e023c2f4857f081a040410ec153007d04060868111009202544878033000203f6167801481af0b3c6288342811f035c07e810102a610d4211851d131209f466b80ed0e0e2c241ec851d19ae1c1c584870d1b1a147466b87071612023c10e85491ab234fa10ec70716120ffc09d870d1a7e0a0c15c8225038a08741ca8d130f42060c5a485ed12b50e563c386df0c3a34dc237421d8f322fec3d5408f8a3a0adc13a82410e0e2c241ec83ff0276363c1ca8523112a32ec38684111a261e840c18b1b16822bbc548895b043a07cc1ac808f023e316a208c9fb088210443f8439582760a7c2aa837908fa0e44576870d197622545b883951a26170a1a4c349093a0b3c20640d7886a108c28e898904fa335c06b82bb05061c1c5848d3f87b2363c65dc8951a7e2032584ccbb0f81035e516851d1312))) (q (ReplayFast.packedGroup 6 0x18c402b80db0136280c08f81a71412022c00881930396037450b81bb17f2100406f40dd8022015c0e58de1142a036c04d8a0303da047c0d38a09013a027c08980670326189c0018cc10c8e050467486310116003c47588e9059206940e48543141617ac2fa816b05122fa42c580dd01be091c121848f0a26052a0d2c11311d623a4279833b080207f42c58503034907f62fa84608397015c06d809b1406069c50480110226019c0c981410c62022c50e81cb03ef264c50b41cb94060d140ddc4f30a0a06966bc8a0a8327064c50e835d1bc228520c9c1131bc228541a88a1903260d5c50b4193871e3504297845e8283015c06d809b1406047c04f809d03da23ac47488cb02820d441a78a15142e135c6d0414180ae026c501811f03da036c4658113069a019c0418a1881b7044c034812900ce0da450c40578136280c08f81a7141207b4045800f0226287c0c980690252019c50c836506ce0d8c50a8a1d142e13042f6840b00ae1b1c341852b17ca13cc0e48a0a80af04a450c8367143a0d8c50b840b00ae18c42fe80db088e03b423181410d6628120c9ca1f0326026c50181ed023e069c50481bb0c4e000c66085ff0c7200440d28a1d0396130450a8da106022f5c50b83131432102c51b8a12839717b40d38a0903da003c089852b09e6072450586c3131506960dd80110d2a285441181a71412130404d8a0303da047c66086390482262c0d28a0b02ce0b0c503890b141906ee1af835b1bd1064e08981930b66031a0c9ca1f0136280c08f8283034e282404f809d03da022c0088009001e23ac474858b094212640e48a0b02d607dc5f481bb039613ec50b81fd119618c406f81930802281c5fc8185143a13e42f6882a83fb00441a6834483ef07b40458645193e18c463d80df06be0d6c2008a15180a285a0d3c9d5034d07c66e7833a834f003c0d341ed83e207b400781a703e207dc50f820104a107de0f881ed001e341a0f8ca0903e2283408981ed1b8e28240fb8a0b03e228340fe8a1103fe287c0f6800f022623ac474892b053a31dc14d81c9046a281415785031b0e097c6d38a00925707fc50f81f7141607b4007853d03911a2e25e8579066918de08d8be283f3044c0614021942a0c1c0fc84bf09822824198892b1436281c010863683f328541628351060e0bec4d1868b0c6d04665098a15058a0d44183812902260db42a48a1f02c628140408dc719b234e41038a091416284426081191bae07e26c4c373022619fe1048dc68c6b082431a4405810600fa1dcc67f001a0c5c0068405141a05d40b18a0500e20b4450b82cd1426004450c834f0772286c235830f06f61a243438d3b0c4a336c51b8115142210042088a02877336246568a06825301cc6f741139be237cc50c83b91402044c6f68a09025228140398135142207f409b8a1d060e2f8a6f9c32f1be3016c01f4927924e07226f7c163140909461288a109bdb0ee4500805b00c200dc00589d5034d0ee60b18a0500b6033c01f8331143509760388553141907ee21b83b481b3021406c402180420b1403983510d1618044d183bd05f628041dc84bf143a24b409b8a0b02d207ec00386270116097406441639bda058c50a4ded863e2fb26f5c0cf1435097608b8119140209745084d85813a36126f4ca171b4228525f1c35317c5373e27981c89b8f02040334cdb823207cc31241f983f226da65eccbd1b8e336c5064dc79b8e28740408a2b006e286c00483bd19be28026e3c3b91456286a66dc34f00e605d466d8a1d02362f8a66dccdb022e045450089a51405336e0ba834f00e631ec69d86250d0e336c039869d1435336e1988cad140e362450a8cdb08c6267c01f8a1300b6017c26c8a369b131a3c26a8c4699b70d3c343899f14260c241bd417583da07bc0f881f5141628240ba8a1e997b0c245098029060e00f2525c2fd00be00ea0b1ca3314360ef40b18a0093ab0954507495386da371a128c251141d1a3616482c7142a284c18a8c3e858706c450382c303722862161c1ff09820d7c03a8cad0122286c502869d061a1a2c34689a30bfe0bec29482c305920ee44a949ad89e614a24b1c52909e60d124a9c4f3142e350450e44cd8226031a263c4cd098d24c6189899a89eb019c39784f50d9522b628a87a287d30f8c1f488ac8feb28944a947bb8fea0a143dd48fb815202ac38248d3886a3622179c01302f2292c17943bb91a6163411489ad04e2258c1dd8a3317dd0eee114858d135a09c44698963024624c41de83bb1392275409688fa935b1634114827911a6258c4d68a3313a126b64698963135a336c46989630ada15d44988265077a0eec09589c913aa23ee1b8875686fb0d441be42f78b1e0bda469cde9027626b4115822918fa23ec2ef858d04f200fc3de89d1197a234c4be48fb8276177c2f08cdf1bd61b3c6af8dcf13aa122447d89cd022203d4234873e9bd7163413c469d86a21a726f4c58d045209e44d685911262032c6d289149bcb16346f24de78b1a09e447d4de584f2271a6f1c0e308350ce61be86891a760ce205cc03301712fbe2c68bee9b9f163413c8914935b0024115803691a7163c2c68dcf135a0f240c388d29b9f163c2c68591078a0f3c6e74de186e60c126efc58f0b220baa3a6c0ab0e99028605080e29bbb06a41354c678106319a39bc3d50796) (q (ReplayFast.packedGroup 6 0x26fe2608b28936f10dc24249b1886e376a4d6c1531aed268e1cc8bc48ecb2fec1284755841a0f02336c43b076d03ce33680f301e229f2336c00301de28e218ac755088a1d92170c431086e0e8a037c06f14aa01d4526406f80da01bc5bb41cd839a28f2166c4bd0539015e166831500ad007600e8309058a048433682e0882b10541b68d9493370e841cf80149327032c0668b0a9317136c230470f8e761d1c4f6870e87030d541c0497b804e06524b1c48d025a1212043c483090e021c2424951805a06524a6c38f0aa9252628d84a5037e141a498c36f1a25028609880a0925712440c384b091ab111446a492199be09aa48cc555097a020c19788b292173284001490989b6311424148f7820e044421a841090d70f5c1e8886a8f631ec43d6851311c123be0d38bc091d709fc3a348e9889625d2465c05f00c6056a461c52f0979222609980e690c70f9c06a48618906187421e8b7088df1a9c332814708de30aa415cb2516f206c45ac446f99de11ba40bc36f06851ece09581f8842f29a410b47258e4a02b440b475181521d423bbc805085a1c623a6c58704cd1b260508c1b01c51b1e40086c387b6201235dcd9b0e311a662f385e5081a03746cc458395422bfc0658ac8897f25ec20c43c18afa15d42c18589124d03a6074841e872f16641cb843f0b6e1a641e04087810e12fa34ec0730d3917be21585ee8d5b09f4688468d886230da341c5171b1d1a0613e8b688c6b018431a435786ae26fa084c229021119fe28b8d368c4f147c313467988661dda196c32d18cd19ce28b8db8825f04bc62c466380fa00ba323c51f10c5191628b8d7e8c73147c4844635851a352a07fc43501fd18c628b8b088c4f09ec66b45ff885e329a2fec191032a05bc57145ed80f200ba2f5c07913c5169e0188c2c806702cc05a8033108d0aae15585e88ad708440d6452b8a3e3722293c5a705f212440d184c48a07054c160431b8636266a27ccc0f13c1135e22986ca89ab147c11482c319ad05d621c827d11de05d2266c4390ce513262c789b0897f0da408f44ad89c2152c15e44998b7e26e2247c51f17f9111e2c888c2832f33cc0cb416b84f605aa1dccb6f14b2073c5be436b8a2214543c74365814610721aec35d00ce1154539435d88a61af21adca7b02050d661e883cb07aa2182069c0bf01a5099e132826704220302128c2510905037628c80dc869b061c193c56b0baa181c30f8326867714540c486b10c9e0c9e6e684ae86270f3c4f042fb98320462161c191032a147c66e4289828a1a02131cb11163a091455d425f864e0baa12ec0951b4902de1f680b682e714440b9425389a2340a128c2bb0572311426d40e981c603a40998418808301040e7895e848f0844352424380ba1ab2100c0a90e9907f62978ab283f3198c241411d86b204720fbc5270abe12b20a0c27b0281039604a80e481a702a40698d51129107c622688d28377061c0dd823e83db144444441e58b9a30a20e5c55f179d06ee4a684b0834f004400680b2834b0db448c41938bca0ae20bbc57b0b1209920bac27d0f6505ae11482b882c708c44a8414b8a4210320a0c51f15cd04a62c3857904c5047e10a8920823309f415e40df80e61b22060c1770351000e0608a1f0006285418f80219336003401e4003804228340ba8c5f143204a40b18a050006280408b8351019e286c1988cad140e26dc4d180df188d03060108a0d02c628140018a01018237ac50a8c5f1432047c1618a0881830c7c06083b91439030662f8a1902520d540018a01004228340ba8163140a045c0604113863e135447b83028043044c0108a1e8227317c50c8163140a044c6c48141142a32f450b40219b661b945098c5f1432058c502831f142a008465e8a1d0232285a0a0c36f0cfd04861a8830903c9047e1988163140a32f450b8351145600fc01e80df141a017402f800b001a19e40fa81a90bfe12fc4b140df86a200fc4cf803d00ba284c0058309058a06a425f82fa81bb126c206408b859a24c2001c00303f1022604486348007022c50a800314020ef450d8009180d036e10789d8813b10040b2409b8bf60592045c31f00220024525405780be0bf2001c0030012017401b40038116027c04e801111d623a40018a15063e1322001c0571422069c504800301be287a001c0110136027404f808b0226019c47588e9098e064c03480571422280c0f680db0b1603742fd8a1d0242189c0018b13142e14041a240dd82260a741298a0e81b717dc12f829c8117015c50881a71412026c50181ed069a036c0458a1501ba037e16180de8117036c0458a0b069a017c04d8a0303da0dc41b58373143a285c50f81210816189c001868d17cd037e50786bb1419037650f837506de287450b8121081633b206dc1291432058c12e8a048117015c508808b141e094c266408b869a069c504809b140607b466086270bfe000c0458a1f01b60dac50a84c1135a003c0e440db8136280c0f6834d034e282431380030116003c0e48a17143e0d340f68627000633042ff84f30f82036c2058a1d06e22854260852881b70d34008800906760b241638a1514260c4c177408b869a003c1b9837506de285450e8a1708160b240f840578136280c0458057028218c406d837506de07dc50e40db80ae027c04e88eb11d2131c08980670282) (ReplayFast.packedGroup 6 0x2fd23c2c7571b96019a2bec57d14f61d5426d471f8bce17944f443d387a61ff2126c98916910286050858a8477171c642416387ae09343e7823b049a058a11dc23b0b3616dc36b864f049a342c3c2423b8b3616dc36b864f049a16d411d871f18ca21fa38fc59b0b6e1b5c327878b0476093438f877911691c7e2cd85b70dae193c36a86590e3a1c7c3bc828511c51e2e2cd85b70dae193c126878b1a161e3a3c5c24d0b3616dc36b864f0b6a1dfc4288c65047621123bfc59b0b6e1b5c3278779830e332239ec13d01520352306c2f90c19093612687b48e5704fc3c5471f8b36332461981b11a5909de01f898912d6355a126c2770e56166c2db86d50cb21b5c26f864f0462166c4a580bf049a068c38f44c5801600f213bc5b50e5609dc3bf873d09d6137c2cd85b70dba182c36b864f1a161e0c24b81a3098a0be43bc4b7994ea340c2aa473d887209fc39e833118551dfe5f78b78815f02c4057877e96f31cac27585b509be147413b8b83164a2de45ac8c6994ea06b4681849c97071cac2758b8298cb09fc4e9c43b13a52fbe0c086a896f306c46d98b7893a713ac615472b900e166c395473d97de274c17a472b8b6e1b5c35881871395090e12186f08e3b172c295444d8e3a1cf20b1c1630e890e5e395813d18e2212a1c0c431089901d603a838085e70f3c1cb41cb8aae072a0b6c16d05e502862be80a098b304c407340239922002451785db0bb2173c0118025021d314e13e8ccc8c8f09ec32341cb8ba2072a0b1c59b02c5010610c8040823701c466d40df8236037a179c00b05e52f8e6348dae8e571cac0a3875c978b2f141a2806301762f8a2c4cd4519ce2fd2050c589014236725ebc06317ad1ece1e1848d14591a363d9848287db055c21c86e7012a36da070c05b01c10b8e1f6884707321a3442d82e30689311e0088344960f0d9c1b482cc95732c1c58083bf1571230622188c08fcf166c2cb87e6919f33243dc481b887e206a418c8cf1a5d07fe0ff86368f771eec4184c4599d621ea50ec5fb14391f5e3f083db0fad30de13a82b8986b017402d805f02a60a7417d444d82a211321b5c36b19c62142616c7c7085e1c4225fc431097d19ae33581e2897f15e425f4c2b92820122614c07903cd216e5e2881c8f231e44289885a8143112c0504c2782ca1222050c0a1090515862b083a6982b10c40744c0f830626f2602c0611a312f9e2e38784897f161422584bf141d224613f84c88d2b378434a84bc852334fc342853d0685099e637815904f60af2016c02d0062044209ac2910a722652094cbe71121024e2bc85870afe16142c782670126030c030813502512fe615485e8889b11342444129893e06a40944bf38f320f6c6984be9827a1cb2335c66b03cd28262d8829314112f9e215887c97cb2dc46778c2691ab10c42f440538012014a0bbc1770181230646a88c097c728ec1b68bc481c3053413e843501c22f2a5f0c17d08112f5e3fc8dad14752f2e6298db6978b0e642198b8781d2025420f44d584f613525c1c5b507f92dee01283b4871b0e141c6806692a3078c4a881e696ef0eec0804b6f8012013447b44418f361702212c595084a110460841978732065a508c96706ea2aca27cc42509f1184e2188a10889310bc309433d88921064572833d0682323a0cbc5910b9e065a5b4c5c710512d9e22189e0963b09ec0f246e982ae04620bac15702ea1332085c10b0dd123be4778d408d5f14bc28b86af0dfd18ee0c4833b043618ec0d94b1b88aa25cc0988a3a962716a429786ff19aa04e428f852f0dfe0bdc1068764961309f41458967143a2aca35ec591182913e61e784f88d5f1af417b40d3827e0f44069460585b6029468744ff8d5e181427f4087810e12f2019cdbd00652b1e1598908957710440758a0988a2120a087ca09021d29f62418bf309b5297e08c8a55927a0b02525c0eb1b6d28f6227845114730a346ba4a1f8b52021c66a4a1d88a225945e5872e92cb08b44b24a19845a08940a8872f1ac6019a4d6c54b09c1259660c872f1ac50dde266896508a20dda4b2c4391ad1250e61a894289f310fc27c4819889636746b6841c8d83083437f44dd94be1b0464a410b850e1372015c27d086a14bc28b81e50ada15c426b86ff097a0cd45fd8417045a054c08589ad1b6e00ac2aa455184fa10d42258ae5143220642a8838f070e2fec4b248f18a5e016425e857b0af216c420d88f10cfd1d663ac8a0e943716c424182930e65286622585730ada07c439945018a5e112c507850100b215ec2d8867f11e23672506c187092208c42868b7a92eb072453d820d09b5255e2508b668ecb313437989568d7b08342e5817d0d7a36ba17bc6b5141a19fa12dc9750a1204e429a85af0b96145c250867314ae36fc5f086bd068623e46328b6704b6003411582f70bc2346c2aa450384a20a3c3b28c6f0a051af62bd8d95082a1af250bc27b05811406218844b0b0a15e420c8501141d28566138b71050610f402c4a13893619fa508c44b010e283e22584bc941b128c6cb4a0b8896121a4b7c51b0bd114ee29d896e94132c6c0884a079b0a030a16fc2c505bd281613e8c9c94072bcc5938469164528062c889ed886e20623fcc4330ff1278e2008342927f08c449f49e1879e13e24dfc9bf164127662d5833293ab2b1c5c183bd170d))))) (q (q (q (ReplayFast.packedGroup 6 0xc42176c69305d90c4640083c90d76200212bc7fd0622204a126c0b50b8e32fc48f40af8b0a02bc6dd421f8b0a15fc3a6402f89d600ba0f1c85b103a211c1678bc4805f0f5c01741c78f320f943c841698b6a0122087c43b001202c4087405380a6166a0a5c157087209f45e5402f805e08b401f402f89be00ba036cc0b0ff100be2da806d049a01b42b080d702d2148413d81e303d600bc1458ab312ce284415e820f025a1bc2017c02f0a4209ec0f5821f0c8e002c5fe80510cc6360a017c52104f607ac2c7843717de10b42bf814b0cc600bc2f68c2682d301b40b48cc081273244049871e82d3035c03685610b6a22540e3816912ce095c600803e82d3158428e81c7064a225403685b509ba095c0b44325838a2f4c24e425787fa216a10fcb830d6609a45d7416987fa33e447f8168838f147406b806d0b1e16d421b81c70b9604d44f6828b0b622acc50482b50a8e12341928257188632441da858717ad071e28e856108f905a62e2894b12ae315a036c06d01ae16d4024828b0d5a00fa036c53f0ac201b4290827b02d2078a0dacd7b19be09820b4cb150c8e2e0c0e4406d8b6a14fc1ff8561053e2c540e38929016a23fc47d800315222a6c54f816903de01b410f8649193e06d22cdc15708720fb4525453f8a3a14fc004803c8a7f310c06b8561081a161c24f847d026a0a2c0d4892088fb2ecc01f4251851616c4128424d84fa274a06bc0d70f6907062da899681af166c2da851d01ae13ac0248dd30e3a058c06e849b0a5e1b0429f83410732234c57787071b8d035e2cd85b5162a035c13f845b0382058c08489e9132e18d40e441c184fe147406e84eb0499035e26f8b150a3a166c2c785b501ae07040b1827d13523514673847d17e634d223ec47d0462303c616879d0da21e5a23ec87f11261e7c1ed8c0e838303740e08997120a14fa06bc51d0b3616d422d827d02c6037424d864508fa265c28080d688b714742c78dd9132d070628c85cd0d7a09f406e85190b1e265c27589a90a5e116c67881c08b3726b42cd87c707ae1f046798d0783c2189a679c9ad0b3630b660787948b370f244d6859b185a156c056871099db0e1c256459b8b3608c42dc86d70c9e277c05687c11a1613ac676870299df02040f54ced9312189a4d6c4eb1b6633b24b2c96518c611444d64ced8b6a09d43e08cc1988600fc4b5807f0e3e0b02605c1a7178910a66a284290b812bb606e82e785ce310a3e0c1630ac303742b08c428d0b179c0f545618652037229fc52f0f810bb62b085c08383146406e849b05da302c676853f19820704342499789d6012226ecc951a5613723e0c7c10a32116c2aa808f132d116e2a3845b0f8127fe1ef89fe8ee314543b8495795da1dea377c51712ad106e218841a88fb1bbc23e46318022003c322850717b218c40e04ced9a7e1f040e08065132d24862d8892119192f5e316826a87170e2c4b546b58a5e2f5c35a4ce39abe338a674c5e50aaa0e242784ce38f7a079a16ac4a30a5e0b5435a43258b0a10341d6832486cf0da41b384e0894314bc2d784e5021712840854cdb8a5e155466cc38d09e113fe27f89ca8f0b147c3c240a7814e001a2cbc59717e924de28b89368a830a342a045978b2e315a645cc8b116d22be146828f071a33c236dc3c9115d0f1646d83c51179184e3c586db0c250e2e667838b006d05e60d5820b02f219fa360c52f0a2e1ad419a85790d812416297849b1a7e1f04482834100ba18c42758390920b241458a81c099af0a3c0714cd197060af2666c6351209305617c88748d8306643608ca6917322e46d48c14994f14bc65386fe99930dbc25e4a6d8b62099466f8482945328a45368002988f311c6c6419997a6066426d4cc1801a002c29f853d03820d0c21044098a0e10242518342997b208c24140e781ce04c4099848291a711544694cab867e14f419a4ca78d4a12f2540c90b150132862fa8d9706693226504872e913b22b444e4bd7882612f246ac5170a5e235435785550af21bbc33f48d58d5e2f6465042d59b2e0d0c270806305a91f5e19483ae8ec7051c3b146db8af61b6c6ce45978b2e166c3eb46af8a5e1abc25e4763827a1c22398c8d50e62051c3b14bb39a562532398c8d50e6107c60f88066975f150c2aa438b871612325d6c7b5050a1fba45fcc89117e2ebc1868bac917f0c2c1878bb2917334246cf8bd7178120de45e88b90a4a22fa37cc6f9106d26a62e789a8993b21ec28a879495932b2464e88b6994315e43224c9d85ba226a564c2dd1101235609f813d109d22160678ac8885b173c46a4429885210b444246458a2e191419a48c599a22312648c51d081932162e785cd000131de25d84f098e3004c37742f180220bc2632c8f7057930ae1b984bc92af14b44ab4bfd8a3a127c20644ad97f612b2435c3d510d52fbe21b8bfc8d0b037407e8684974f00341804145828a141a5c1c05d00c20572568cad1174e0efc5ce4b49877e2e82348c68f12263352301c6030d21206621888189417019465549e98b9e10d4264467d92c619f24a5c70308521e5a471c80308521c6245aca090b6210c42258a0f06ca0dbc1a2881910a3004407148458b62283a261c59909851f263e487c68f1f34743e546d990fe10ac44941f78b721b5c36c86b103ed1e2e2188a0a875715941d545138a26) (q (ReplayFast.packedGroup 6 0x165466282990dea1b5c36a83610d62193c32c89cb0f9e0b8c1188d2d047a16945e784b30496067c0cd801f011a125429480070d8906f62da834904520bcc0f140318952078c1a482290b6a03840e28283051206f461a84f10062148c14c880e806329ac13e851f045233c44a48385032a2544026803112c23192144ca6b0b9a09f4114843902ae0bd401685730ae21bac26a8683002625240df804b0a660a240f88342869312a4189c19101c10b563118d3c853b1fd4385426985ba27fa0dec51714ae19cc2968191037a07546288cf109ca09a41ec8cf5089a0a720f1c0a103021aa43da40a1805e201c6e180a107c6038428881e305aa22942d8889306260f3c21442d583c60384050834907c6116c24e82d5086611f42d887ef100a096c37f8809050615bc64c447d9086225c446814309f10b5628783490b220f8c07087ef101e11f42d881350a5e079437f82d5097a0a4c0eb8c0109e911f61f185b101c2201429786ff08fa23c224ec0e10e4e1cfc3a485b10a5e1bfc25e847d850610f42e9850f0b320f3c6198c311821116e14088ad0b62116a0f1c0a101c21c642e987ef100a050c5b340a183c6127c1a4843707c6128440785cb0b6202846a2847d0939078e1a4849f03c6370a24ecbf503ee181422341e387c6143c070849d050228040f144a18a22202a24fc71901c21fbc1eb8cc50dbe18ac39e434986921c6440085ff10090d2624f834907c616d425087490e8a22d42e385110e1d12866e18511089221fa24fc3491ba2331436b86930c9e1fc4288887f09261d121a4c3490e3210bc400434987c60d2424f8719088e02b4400449f8a2a1dec24ec80f075316c450483a8892702b411f84ab0fbd02862c880a088fb1644471877701430e6425f80a0875314bc09a83a90979116e2c8851715ce1aba1f1c3e30f69113628b8a570416128216ac2d50cfd07de0fb85590aae24d2223c6510aae158c4ef44118156250a0bdc17b0af90ffe2e586bc87eb128c65543a98a3e1d9219fca2f0d910cf61b688ee85ef09ec281407380e618da14fc29f17d10a1e13f8b6e806710cc019881c843f214464741ff82220254208418984fa07fa070c287031203840beca1115660a2c629814d0a920462070c02f050e06242da80e10a3e08a434081c5051e0a3439784f5115e16bc27840e1805e0a1c0be852f07b60a1c0be852f005e062419e879b0a6a2da43f3821f0a6e09f42da80e105ee1cba10fc88f19fe315a0bec02f02fa1e6c6e1821e85ef30640ffc15304ea0b020ecccb9097905f619e802f050e06242da85cb0056145c35e8ce707ea0a3c146825b0ad6336c27882af1206154c60c830702fa076405281ff030e0bda0ffcb2915e62c445918b2700e607fa17bc59907d216dc36b8693075105f628b82f706da05f20ecc28f1832145c015827d0d1612f419f856d0af2235433f86310016076447b43a9875220421fac5170056071426d80590af2328463882f6867b0a1c0c48b09005e0a1c0c485b5067a09f450e83f4867b0cf4147815704fa0fd4227827517990fd60ab827d15ca0e3c676433d8a120cf21f1c1870d510f7e1ef8ca28313341c143802f043e06240fe83db8f36370a1e9c96d0ef5062610f81891b850f0613a82be867b13842278451183233a461b41898312330c3b84325830e225c44188a507b6124c28889e683e310e419e81f0850f0c9414342e38a221de43e7406d886e0e641718c0b117201b21a4c59510020f8c055818718e50c966af862685db164417642f384ea2812176c5cd0a362fba143c02f043e0a1c44e8dc2850f087c682877a84af0a1c377421f805e201a0f1c96d0f45071613e8c3683131de43b8416992f2062447d41299baa263206bc27d135102be1e483d2812709fc4f4402f89be13ac17981690b96078c017827f0a562c544c48638805f14740f1802f012602bc2064093949e00be1798093038a16d40b4851d01ae16c40f1802f0b1e26a4094840d043e1a620e2c5b5145a255c2c4412981260bcc0f185b502d2035c2d884d70f0e28b416d83f5162a04d40e2812905da17ec12b86d91ad6060c3bd425785b6095a176c435083200a44cd412982d2035c4ca852301260bcc12b86d90252130c42b4257812616d451685bd0dba182436b82f312ae0bb412b42f381ae05a40f180dd093614642d885cb0b1e04d4509852f066a12f45378415112236d20b4c16903c5024e27581e301ae16d401782f30126116a179c0d705e628242d881e30b6a04d41fd84390e661bcc6b442f38382078e1eb8349064a0c442da84eb05e60ffc1fe81e285e7035c017831105e613ac28e844686930f5c2de850f064a035c17985b10b960c44017858f0b6a13ac09a844d07fa10a413c81e306922e8c27b8b6d07820724496849f1b891136179831109d6143c06b802f088f163c2da89ed0127310c04943ff9a8a16f45fa83ff0dad10a637086210dbe1874449883f17ca1d12179c3d7062213ac2da844d088e11f416d88971142217c17c82f30852223223eccf908f9111e226831109d6147401780d70b6a127420680930afe111a24eccf905b611f6450860d10bd024e13c8092889b0c9467c84eb005e16dc36e860b089a20245e187fa889b16dc36f862b0fee1cf4390442987fa211a10fc9a5043d0ffe214844c843f09e410f432595da) (ReplayFast.packedGroup 6 0x126c297807189d61474035840d06461b942aa406b8372076c2aa40438a1214742c780430026004416782d905ae103403584e906da13f43c3841308aa2ffc3ab8071026a249469240718b9608dc2c585f503721552035c51d081a01ac0c584eb00860b5c00884e106de29ec2a48347012607842038ae300b6378a021c043068901ae61d8787008735041b784e0803321bc43a852510e5005e6af806b063a005c00c80a702160cc465b803d00b600240b380cb0086030c511404380d60c7400b8019014e042c198803d001232dc02d80c300d6005c00c80a7063a042c65b805b066200f400481670196044c62f81f700e20b7c0ce8ad715b2097402141138226030c0d081b10339059e6af806b063a005c00c80a702160cc401e8009196e016c62f81f700e208640018a8715562abc0e986d304ba2ab408982c501860682085c10b033609540d8829e814f006418e806b004e32b401b810b00b6017c12c8c85014e15cc2c28a06814f00646568027006e017c642831d00d6042c12c824f00b6030c00786eb0b1612dc535401998be07dc03580191abe04ec4b58331063e059c05381ec82cf25ac00b81b1063e0cc462f81f7002e0c740358d5f02ce0bbc1be8b61177209540678ad886fb01c4023861b04ba180434e8bb085df0df45ea416796be2ed412a80cf15ad029e13c8cf509d6064200bc3db002e00a401b808105dd005e1ed844d199602043de803f006e005c1978bb901a22aba00bc4cd00d60c740858255053e066c0b380171abe0c7c0538003155a17c455840a786f2034452d80a70c3227aa266cbb101a22aaa226c3db05df0bbc5bf80d10c862a721edc3311b6625ac01f803d153a016c00480cb01862b121bec255148d0c76035801904e90bbe5bf80cf158901ae6af813b14a201ac17786cf133e2e345c48cb10b062a844f5861b0c020c7401f803d00b634ca18ec31d06fa2e2a00cc01907b60bbe1778b8f01a2190c55043db996200641ed813b00b6160c0618009085313bc01e43db803200dc0128aa101a232dc5c742ef910a2e3a00cc4e300310b7e56a80cb15550b1654e81b1150d0a7e5b180d1152d00662df801884bb186c300837c83432a5c0658ac28033006427781a0848f044412e810c8417061c0c1878c83db2cbc5968a3f165617c459841a19abe04ec4b58429021500662df80191abe04ec62f81f7091a122c21884ef12d6042c630868f126622fc39a419b966203445434019803209b404b819a833b2a1c0658abc833716fc01c810a812f13bc4b5401984de16b400c802518fa300c059805d001e025c6ee40198b7e09bc0f68d5f0216095462f81f700322ac45578003155611ac2f8830f155a0c7c0cd401981a2296c5b181a1033a00620fbc3291885006600c80f501a22ee45d880450c32185406f8bbb014e0c7c34740a78ce22ec445f8bb505be0b1405341ed8e5a0a7c09f884c8337113439c410b8216032c0678ab0821729840688ada8163094c12340358952082c05880e1006a014c27282ee8163066c08580b104fe147c2c882f5085a16040878a49007902c6058819b07ae082c16d871d03da173c1ed41ed8b7a1b5c35888350dbe18746e881f703da20fc44988a5028e35721edc5910336147c366420b833609fc28f810b087616446c983b4833702c425483da821713944b540fd800e058a058c0b109ca173429585b3033502c627280fd016200f207ec4e5095219cc2968a570416145c085843b076a36a433b802901f9042e2bd810a830b23240d187dc8243017402d8294803b048433a86170da6061400e437d86120df20b8cd4302e1031646088c48073031406380090071130e095812d12e512fe5a38b8503622d9220dc47b1b1a106a123cc1f048e335225ac13d0e6d12ce2a586a28957300445944a78a3e127a178c00905e1128e02e805b052a308224fcd5f19de00fa24ec03f092b020c6ac447d80ba1aaa230ca5d167a074c5c0445b840e307a226c13f027a20e21b0c5ad06650d7e1b0835f173d10a64d2810687c71a3c48984bc86030c045ce43c390d60ff40af8731160908d611a8c1a875b16c414581b512cd0e1619887d686ef2a9c551830915490d2601d86e316f50c961e1817514590c8653c830312262902179ca2913860c24079c0f315d603cc49d8a7085d336444588c1e85cb28a4497830b13850b8e37881ea834f069c4ce4299985219aa12bc5b10b96163c25a825685130404047846082db1474265816d0351096e2cf859d0df62f0a060c1a91a86030212bc2e9075a0b9446e42518ede02b445e424b84f609420bbc5ad0b1a05dc130423d8006242c0e98a988467003c1198a6c8443281c25380c283cf179416041bd8de2079a0d2cc1511cd067e2d886ae81df03bc285419b84ae19ca0c4c5cd12dd043e026810e829701840318542823f356c36d40eb834a3322046c57718a900c6018822106ed014e0098c5c8063055c26686e90f1628f2015c14b00a603aa003c1e30b6a12a400380e1062608a428f81c5051a0a3c01580310b5e17dc45784f08063147c11484f51ade05bc4ba402b8056096c66d401f851e0a345fd84f50af21a0a003c1e30b6a12a4003843b062608a429581c5031216041798a0b003e047c436401f99e20e44190832b075d001e0f185b5069208a401880e1038a060414181bd064a))) (q (ReplayFast.packedGroup 6 0x42c0d2416d961a0a845db412f89d2006c22889970092059409c8cf509be04b40a584eb0d1e00642a981db113e258c420843710ba0be458684b51779006e00d84df0a3a05b40ed84e9113e13ac097401b89be13a40b2812d0a3a113c3ab81cf0aaa1cbc2fa85fb04ce006c13c8233116206d200dc16304e2340c00d889f03461f420e7c16509d2172c26f84eb025a163c1c7847502f6123c0b187d104e2073c07a889e836f0be413c8ba082db3484693855482cb13a440681b709be075c0b281ef02d9075e26f81b7084604b400c843d02c627040eb870d19f2345462b41d7805e06dc2ec858f0b620e5461d82e118e906de0b2812d036e058c26f802f0b6a1474227845102f604d4033892503ae26640ed855483af0e5469241b789be00bc024812d0c660594227845103de06dc1c78cad091906de3978bfb00ce2acc10b416589d600bc0b2840682db0124096851d0bce11d415e80730aa9006612a81b703b613a428e81f509be227c275812d09fa01243478019089e11443ab81d7091a07c4260805709962de4102825702d907c60968b990406096c5b541d789be13ac347889f086e11cc11e8057098221945ce401989be13ac3478255036e076c0f981f109d2227c09684fd00320be414481d7086e11cc41b83c71739075e41681d716d62e6412dc4fb106509560f886be847b08140b641f58aa606da0f8c4e9025a06dc0ed81ef03e107ce09685cb09d207c626f86f883b713ac0ed802e83df113c2288c18839f137c0dec8f5035506de291851d196505ee22881350de5042e419825b0ffd012608584e9009105260e789be825f10f409687ff1066096c453404980920214275803e809313ac12a851d1966137c02485370a72053c03f84df009214740ad84510256120c2bc86e308190126275812d0a3a01245d9814b02b504b609680270ac104b6275803c824b120423b80370aa9047e3b7876b19a61c5208ec65f197900ae166802b0af607c208dc989048d045e0a482a708e104560a187290b7a0a0c43086de81eb068c02b40f1823e0f12072c7ab093d037e114851f04f60a2c50889670b6204d40fe8cf5025a05ec0de40db8256370204fc62d0186027c1d940d588720282059c14f0133112c5078215090502566f08dd505a5022e3a8823d0f4101ce1ba85fb16e5015e0398b57065e015a03ac0b5016602641d740739abe01cc5a8801b0dc501ce522801b007e0cc418f8b590be22d4a034c62901a9015e00d803e808f28ec05a40459222011200dc07316b2011c00d808316ae01a402d807700fe291457d846b00ae2d4403a80ed01ea03c454a8af1012a03945aa8401069e0b5451b407580ee29140418b5700ae2d440398b5900fe2bec235801b00d2011430d86010705015e03a805716a501d60418b5700fe2bec03b8a4500e62d6402d869d0d12185c4f58a95077a0bba039c33100361fea023c04716b6020c5ab84690229011e5ad808b16a601dc522811501062d5c00d807300ea020c5ab835301022d340f78b4b022e1a2469d8617008e2d54164811d066e0efc5788401025e2b02023c047162205bc06d407596ba046c0418b5706a6006c03481f500ea1a1c312864b024a0b7a045cb5b01be022c5aa82d101022d340fa81ef16ba24c45a5408b81062d5c1a981170d1234ec30b808b023702045a6408b81062d5c0f981f5169e2d7403b8a45011628dc0228401081603b462c8af0822f006c0418b5700d20dea06fc0df022b01fc57d408b81162d4206fc08316ae2d6c1a980df0036020c5ab80691a79006e0418b5700be0c1c00d8b59061e0c345a8866716a5006e00d830700422d740418b5706aa006c183806900be016c17e8011001a134c040807701862bec5a68a4515820c740fa8117192d006e0418b5700d22d4c040807700fe0d441848b4d148a2bec5a8831d0c2e006c5ae81f5022a31ea00dc081169a020c5ab835100fe2bec03b8a45063a185408d8b4f0c361804311806906862d6c00d8b5506ae100422e846317e1006e0408b4d00fe2bec03b8a4502362d3c4c78991059e06dc5a5801b05f50d0e0408b4d00ee29140418b5700fe2bec18e861b0c020d44034846906fd06de282875512a6131c4cc401b803619040418b5700be07bc0db87b701be13cc5788b5b082e0d2a18ec04705f732b4588409581da03c4578809513e50bbe3168ac0822b045408b82df95e2269456042d98b52335435284da85af30ec1ca83a2858b2014215880082ff05fc4cd42ad91f22ba44c5429f84fe0792000c1e5000217a212ec60f075505ee663813502f628444b38975033209ac09b816f19ea1bc4313425997562d24569425582b200fa0e7c1830f4100de2458bed090a10c424589b7087209540e784eb016a02842f385e309de1d4403f81e1006e1524004800d03d6251c1a181ed14ce2a4c12c8a8c839f13ac05a80a10a4614c446584ef03c2189c3a88549000607b444d87a111462a0c0e784fe84b3102c44542558a92121421c85e70bc6122c2758191053205bc4bd423d847a2a02127c40108ad09262f382ad0911074e5948b7d03a6296211bc2fb02a6019a0f6c18703061eb20d0c5d5177e315a0cec5a1049218bc2f9419b885602ac1ee8c2508dd062e349864f146a059e2178492822701fc371410b89d626ea053ca21048a2912021c0430127) (q (ReplayFast.packedGroup 6 0x1d2001c1f70146000c0198c2f012e0edc1d985e30bce16146a4840d013600146178d5f18be02f4057818701a603140f58a65056e02a40ed83d10eb902be4bb80a9015e2d1459f8b47148617c459c40bd863e289a057c31508860702051c1f70146178c1db802500e9028e002800312e60abc61785a9023a3354129858d015e357c01980e70552028c0f584ef1abe25ac1d98585081a1fec172870b07aa12fc55f83bf167902be2e580af099e0252001c003013607c42198c010cd1000e2c6800503e2178c2ec809b086630040ba8c0508ae2fdc2f38c2f104607cc15e80e706322fec1b88d5f18fa00fc371812509da000c06980bd019a034455b40bd817a2afa0f9c09b03e210cc00289af08ad07c604d81f1073230040fb8c7d076d07c61c2814483df09f421c8276813713bc20284ef093a2fb401f8db30bc6179c218848b057a026c4a641db956a2b7c0658b0e81a71c2c3b980d30f4d07661e583d110f1075e05a8d5f199e091a0c6cd5f199e241c0c6810c817f0b14069893f10f102f605f80bd0ee62bdc63e80cb03a706445318a91017e1dca0d7cb3d166e0c245a1419383ae0642001c003035e06443858192835f270c4978a290be203ca0c9ca91151e2a242f88a8a831312e40c44175856a2f6a09fc13f10c50516621896b076d04966af866903d5044e27482ea819307ac01385fc800b044c199857b09de0014064812506b10016277800512d62aa2089cbeb185e1b9408986e318920afa092cdb307660ebc652893881eb1634247851f137208a409240c989de36cc01f849d02b224e2027c7ed11761db44388393085e0f1c4eb400f8eda02b445d4005801e00144ec80ab10f9003e19980a50af60ec41d985e70dca044c1604005866602942bd81db000a03b45f58725000a03b405581d913b230bc07a8253035e15ac53481ab14ea077c005800f057e064c13d804f028a32fc29281d30ef900160558333014a15ec4ec8c2f019205d40f78253035e15ac0d58a7503be002c00782bf0326001413d804f028a0ec4382874f0a4a0ee20f7c0f503b105d60ec89d9185e09f40ef80f4819302ac0ec8333014a15ec0f781751ac221e41e880c883df02ac0ec8333014a15ec4ec8beb185e1d4c1d881a30bce015c0efc56b14ea0ae2064c9d917d630bc0d18057035a06ac0308065001e004c22f830501922b420ecc0a5066615ec0ec81db83ee0eca0eccc2f01561f1a0ebcd5f004e13520e7c9231211070621f875a83771cbc03384db040e15520dbc20908b506963b1872b0e0106761188bd1050a1bf40d8819c8313147c0c841478436051c0d9863d184503be077881e82db348c1a2416589221de40c3894e80eb01d41db41558b7e2c82092c47f024905460c3823f0376097432a414b8d62061c2b3412f92f20b74096c0a90e75049e09a8900821f09fc08740b380c602ca085c011157503ee0088b1281f300941c540f78af23282075c27d18c902ee13f878481670194583409991ae1f92045c2c507be21e2037c27b09d601b63d584a6808f09b412540458b1e26ca015c1810141004647480110056151c5cb40118862112c507857b083233540158b97008e01143c5801106560fec2808bc0808f112c218836306d21d62022c02b0f160cb45cb402b889610c4015804502aa03dc6ce841d0af6026407580b2808b10c4225802b1b7a0044022868d0c2615ec20d4045889600ac50480bb008d00ae01588450a5e00ac2258a1b116900ae008844b005616a426181f88057004428081630032112c21884630b9e227c036812b01f2283c045857b0ada10646ce8da10242240c14a80650422056c015827301da03ec02b835f03be130468b8bc100de2e6c5298b911592011207cc06d02560044330408b8022112c2188a0f0af610646ce8da111e609cc12c406d802214042258431090613842bd85370a7210646ce814f188d01660f18750805703e4121401188960044015815118b60564627806680572e5c1c78019089600445fd855100560164036402b80222fec22584310aa22e5c02c808a8023004422589670862019402f806302162e5c1b1836706d200ac1b2410b80c6017c032844b0862055c1b2836301d612142bd841b00120cc42694011889610c42e7827b0992042c2a8812708320044031836306820dbc0718b9709c2003c00485eb05661e4c5358102802310c4225810b0aa2049c20c827b002206242b684830132283c1ae8c5b0a0a089c5cb807d0cb50046218844b0216049c20c827b068a00440718d8d00b612b41c041278af60e8466b84828217112c2188d9d083a07642b9839f06de2c741a240af86e230aa051cbeb056225ca045c3870712112c40c808b0262049c4b983fb0f15022e10f80a28093084c033401989d220342c7851d003210b4024812d011609f40b180af172e21141c78c88815f0704045c08b09d6200405786ba811700641cc812d0116302c0fd408b897600ba00dc54909c100662758019009204b428e898909d2317c6d9803f007a1eac4b5848912d2155402e800b005e10dc1ad81c30115006609680490a3a00640b284e909d6137c347801b027211440a58cf5021611e42aa81db113e06dc3ff410b89d2006c228812d027201240b28cf509be052c09b805b09d61a3c00c843d025e042c203802e8217227c42089d502da) (ReplayFast.packedGroup 6 0x1c08080b301ae054c5fd40d781660a34033804b009a178c06b868082030d9c4d5400783b600c41eb859300660de40038043100a33fc40d8c1081af0a340598c811ade2fea019c0450066054c06b40f789060dd426d401b808a010c28d801b023231bc29e83f509b603dc270401b83b616d413a804504fa006c15c40338066017c06bc72f19e1031e53580e0809b09f40ff8db6806731bc02285b5023900c6022827d0086055c189803300622b942278c6f14720af2018c04503b60c4c0198031008611e40ea804d090602cc539404d808a0c4c019804302ae260402684390b9615b40ee80e08067055c21c828f12ca00ca022c045000e00ac1eb8136808b0764050401b84f60acc15b801b158d010e02280c70202035c0a080430bea065c050404387ae004440280451566001c080801119ee031c0228ab3000e16642db86df0c3a010c21e846d06f224dc2aa8b691b55035e063843d008a004416280d701be001c2cc83e9100a18442db813b0dbe33d430e85fb197504de4de87b8823b09f452f410184fa16d4080811d02a62954356411d8202031c22a84530b6a2fec03381350389040602180c681af011418940c7808a259c0038806808b163c01780450972035a022c045002216d41fc8045023a031c080802e818f011408e801100de031a08ec0110d8d031e049824d018d04060c08d00818f0b1447d8513197d0116219804500a9030639f84430e91026e1e685a28133026427587aa813313a4017880c80a319ac53d800b00a2034a036c27b00d902562d88114809f037c038400f801e013a038c4e9012a13ac4c48099012616c40cc801900e228b428e808f0102026c25b88ff005e1e8204dc51d0421023e09a85b100ce13d4508808e813316c427584df00e204d42e5858f00b60a4c6468455026e03041358587080e30fc648409580320fe4038c4eb00e201ce2628027031d01c628e805500e213a400c802f081a161468f8279078501c602a84e900e201cc42c84df0a3a0c8463b802f0032217444f87a1012a213c0c18200812b0be41e6846080e713a400c83fc80e313a403580550126147400c84eb0a9232d4047810109b612f422c820708660e64573841f0502260c14a8d1f04ae3582035c51d0b5e01542758321012616c40b185a90af6006465a806b0866107c33c88f30bf231a4138889f00ae01c417c81a30f8901c6566875f0fa101ae04980550a3a16bc2bc84eb064216c42d4827102c6006403885af0b52227c2d885f51a06217402b82f901322e7a02ac2e70a3a0ffc049805508660e643fc8b8713e22f1202ac019012601ac29b809b051e13ac60c85cb044a137c2c7828b012a01cc2748055023a0ac4063886b07fa2b4208ec2751271015604d80190126147427485cb044a163c1ff80e7128235345fc82170e361c7c02a81490239085e275896a813701ac00c82170a6e089453e848308b204dc26f809b044e13a425b8549057a179c1168cfd076d08b628e83ff044a172c2c789871af9089e28e840d0b0e13a42a4826b0781089628e8579042313ac108414987ae0892035c51d00d6052400c8579097a13ac600803a8293089c2bc84bd09b60a3c00684e90032085c26f809b0a3a1a5460084f5055e12dc017889f0292015a113c51d00d713ac0358c90844b351410fc95717e9085e0308065051a14e44aa4213805e170c4ab42118f56310c2064209978e1b5c2e087f1104106860d085570ac632a20eec1dd0cb9081622782ac8407149c3018c0c837712cc2d4854f010206ea100c21b05f22c62099ca33000504c6098813312e507e6504826e81eb07e407a41c9924e350c0e441fb8a8e33520fcc5bf000507d600189008113022435141f384da0a2c0da41f187de000a0efc23f0ba6194c3038c9283b703840ecc0df0321075602e805f1ae9074e145826d09ce06d62d4848304660ba40da418597da06120e8c0ab184901064af804103a22c5a0c2cd5f04f636cc3d581e703d5043e2d885a904ea006a021c45308aa306200dc57b05760ae4042801b021e0894021818509c20b2c29b8c38821f16bc2d881df00ae16a4087816b0327064407081a3113d0616229891a821f16c42d487bf000e1f3200dc2b90576286408782b9087a006a04cc185087e0262087c5af0b62077c02b82bb027605ac08781a303250706463823e832716a40c981bf8b621f420c9c2bb027616bc2d881df02d6043c02b81a303261e3c4f04193857604ec2d785b103be05ac087805703461f2a087c5a90b6216bc44f8007021e1f8427c87da821f16bc2d4889f0462043c3d48d8110d213ac468410f89f20f3c60787a481fb152415f401592da1dec0f1818d0876164414f80fc80270e741cc839b0026043c00a418d8f6a1b1c3bf4175806608da08ec7f50e8d03ae13a82f681a733740f540c583aa1e4c66881c88027004c28d84a5037e141c40b8420815f0f9c4ad40a396ea2e2c1508b00813706a44928bfc812f0c34497407580b60174116838d126d00ce0a68118800b245448b85e88007138c27480051abe064c313809b00060764617803909de00f44b58db317da00240e980eb0401001604d800303b230bc01c8d5f09de02f4274896b0f562fb43fd862705f2074c4c98adc8007000c0fb89a10cda09f421d818c8007000c6af87ab004e1ef427685fd03ee)))) (q (q (ReplayFast.packedGroup 6 0x1fea02ac07f000a26d433481b112f9014e2c880b4800b00146d9404b87d2322a002c5df0b1e15b42ba85e10b1a16442ee805500c202d40358053056e0acc025800504ca1d4406380c280d702145bb815a80c301542c685910dca28ac18f832f1abe018415b832513a101862c682791bca379c4fb89d080ab177c2f0859100aa01666af824680ab164405a858d00aa177c2c68591010232dc62f87b3123901563a887bd0141014e03180610ada15d415b82b301b20534132804b8bbe17842c685910bba02d4025404f83da2432025c0590009010e2df8b1e806302d458f812f1509006e018801b0ff60b1416e8cbf02a1006e003801b11b600c400382510085006e018801b197e074c02580bf0d2e1d82025c7e30087061c0e0401b803600c600388bd0e9e21e465f8187047e1954315813f005b13bc3fd401b803617440038043005a236c42a876f0286062c33286a7054a0a0c241843d01e22dc2016ccbf058a13bc015c7fb05ba054200dc2c50036061c694834c8037194c30f86070baa157c0c384ae800f00b41628bc70dae193c349804b000e006c0568167088d006e016804b058a006c0c38030803700b400d804b00562f1c36b82c50b8214443a24007809600ac5e386d7003600b4162800704761d3a025c09900562f1c36b801b005a0b140278449000f001c016804310f220ec1eb8114805700b440288010bfe006c0f185b5012600ac02186ff026a012c1498cd880972f1c3708621000e1bfc49b828304320a8c38b404581161d72015c4df003600b416284e50ff600ac5e386d7008a012c027c7690b8e326c2e0404b800e00b41f58043011617fc08a883a808b00ac01684e50ff60fac0038043008a21e441d8115005a006c1628c7f0e9d01165e386d70d2600b427287fb058a3032015c02d09ca1fec1f5801b058a2f1c36b86b10d26011402582dd00560e9a025c02d178e1b8431086df0c3a0fac00d800710f220ec50a873a8057159401584b0808b2f1c37086210dbe187427287fb008a001c01683eb003621e441d8a150e95011601684e50ff60fac162855b015a006c3a040318ba2068200dc007005a006c0c680750126010c29786ff194e083452b87e70b721b7c30e84bd027223f449b8379087a0b141f4804a8037010c01680310a5e12f421e86ff05260a0c09a8bc70dc2188436f861d058a001c022887910760a8c10c893706f20e3400d846c808b00b43618031008614bc25e843d178e1b7c30e802d058a01141bc804b88da2012022c00700861bfc1418937043227e43f74031813200b416280310526323422a8d45100e2f1c36b84a10b8100c601880070a3e04d402180450176017c07b84f5050608645e386e10c420a8c3f74045806209fc01683d70a3e04d45e386df0c3a0b1402185cb1902201402283bb0eae29ac02989a902e203dc36583a3032a169c21e88ed050d011628f827f1ae213d2018c02d058a2f1c36b807108822f9c4b68b68805b0c440218045178e1b5c01881351412010c62680190872172c13f80bb05ea0eec0a78067005a012c1614045989a004400380750a5e1bfc28b84bd0812114409082ac8063011409a8a090d62010c6268019062210e40088733029e019c0bd80310f36013c6a285c0809f359c67580b3139500c649b819f00f6178401840458032004464e80450b82172443b4045988a0cec3ca4043808a013c1e4804500aa010c2d8856d00d635cc0f1406b80d601142d880d5026e16c40218011008a03544de8771011903560358045009e010c0088ce50167061c622408d8aba26f43e44055816616a42d8807500d601543f481870119015602185cb0ada0bd42d485b100ea00442d7889f00d6015446688ab009e14343268caf023d02ce2d485b100ea01ac0f6808d8b5216c403a804300223594208804e80eb001c0b1404f8086006402180110b5216c42d78075113e22ac3ec804f116d01d603a80430b62001c0b181e3087215b414f8c9d0022164c40185b90b921b5c62b864f11321f2203ac5b1000e058c02180110ada31143ea88a90b921aa469a8181193a035414f80a08087011402185b1031a01ac4084043808601142d8818d00ea164c2dd86d70c9e01ac44388cf030202842d8800702c6145c2b689a904fe060c3c040758b26312a035c0450b62001c049816280ab124424b88e0808b026402285a91135011602285a90b5e227c02783931101013e50685d102c901162d481be808716a4516404189de2fb2017c4d11565007e00f85af158e14ec2a0802e8067257c02081cd1499007e02180330126001c27881fd00ea05e400f816b00ae064c3df401f8a2e07f4481801e80870ac415a810f0dfd00ce2978ab3183e33541468903005f1bb449b4007800e01bc0038019000e00bc0198043199a30ec148804509be013c2758d450e36165c0e3821e808b01540034033800e013c003802f096e001c017803309720ffa019c043000e00bc1ca80330b1e172c0b882d712b900ce0038019000e024c2c983d7000e01ac16280431a8a084c37b4007808a001c0a6828f19ea0c4a003c007062500c6086897f0221006e1f287fa800f011413e80430066001c28d801b051a00c42bc808d0bee0cd45ec8c6b06c631bc006804b0bfa1a02018c1db008a001c019801b016616d40754007806600c40ed80450086) (q (ReplayFast.packedGroup 6 0x8a428f80010062285c49e8d2b024900c6000851f045213cc13d8125042a09ec02f815902a601e4029829901a60312000c4f309ca05ac0008d2b01be09d2000c16b19ea147c11484f304f60004032806318a2277403a804902ba09ec03a808519062b8a000ccf504f608a428f8051006201340ba80850002083c571405184f60142002c005113500c6002803080fb001444f4059800a07b2022c0050ea100d60028840805b00144064023800a1c8a00ac0051145004e00280710f61001e1cc8802800b02644038007000a0f4c00987ef009a14aa009c0a103022f1c36b86b113961b7c30e869f000a0f4c00387ef0282200c38c880b138a0bb440283cf00b1001e0098007000a0f4c38e859903c602841eb83a9030225144054013800e00141e98015100a1c741e780950e31001e40780070b9a331436b83d3002602fc050871903023382009c805000a0f3c66286df0c3a110c5b88719006a202436b86b100260b6c4954013900a00141e983cf198a1b7c30e844316e21c6400380131b7602943504007998a1b5c3588005000e202c4e58181014200d44178d0d1009001e4058cc50dae1ac400283d30a22272c0c080a104fe147c06380351006100c40440059002008c5e386d70d62001c0c089cb07a600b4002880a805b2f1c36b81810396062c38c402390020b146724007978e1b5c34980070ff600b440182691001001e1e980a104fe147c00380bf1abe008c60481ea800f00b400383070952200c03e8511101e2f1c04386e10c421b7c30e86d7100220143f786c7081e052c08b8044805b0f4c050827f0059021e070880103022f1c36b80ab13890116022842480ff09045d6880e80fb001c1048dd11889014e095892305c5013602685d704fa08a4029404d8f7a17642e7827d01220af46af804c80f710e40f78d5f07da1b9c07c8025016d019e1f98002806303b401840498a3e11dc03d847f006e33c2018c8eb005b147c06040118092113c22881bb005a0fcc4c4807f009211ec228807d0ff60fbc03380110b7e32b405e8087007e00f44b5803300ba002c1bb8097038603740184097931227ec0834087805a16fc01683f3131201fc024847b00fa1fec1f78067007a25ac1bb800911f6021c0834049805a0fcc1f7811309d200b403e83f30ff60fbc03381910b7e25ac5f6804912d200c60b4803080ff00b41f983ef022501f603e802c808303cc04b89c2805b07dc05e80410006019c2e5802d065e0c5c63389890012021c08385470a9a3354140807e810f16a4085402d891a10e42458011005a019c42c84ef12d62224075402d80ce00b4274870a805b021c044802c81d70b940164089835e022459a830b16750226186830f1665021e33d806780ce021c00885a90b96024401381b9091a10dc07589a6810f019c1f987aa80fb11e40fd406780fa08ac03e85a900ce000c5f581f9189a1d5a033c07d00220fcc1f7806708e6178c2f381b70b52172c4c480f103d1019e03385a900c6113c07b8089010e1224124827f1195019e0db85a900ce073c2598c62810f172c28f807480fb01f408285a9020603ec087808707de31b400885cb01e3230c078410f8022114410240fb80fa041424a83ef00ba01f408180110b52172c07d80f0821b019c47c8d5480fb01f421c81e080fb01f41f9898880fb172c05f8a1f089e1144001810d00fa019c00185a9024d043633e848c820b178c3424005800a35ca080c005025103c600281c88003001400040ef800a305a075c00502e10366002823481af001411040d5800a1aba063c0050859030600289a8817f001417a40b9800a0cfa059c0050555024e00281e4811b00145f1408b800a36d2042c0050209020e0028bfe80ff00145ee407b800a2f7a03ac0050bd101ae57c8ae108162bd202cc0ef1009005e00b8afe80ab0b743fd404f8152061c6a9813e809726243d58bed0c4e0a74542402f84da0eb401781f2809302f40fb8c5f06ed01161a782c70671001662f8045000a17742aa40458b1e17842ee8045004e0644375816f19c501160258331009e01540528045009216342c88751145a16346af86e704f1015602280050b1e17842c685dd130a07b4029cd5f03d5013e2ef85e10b22075c2ee80050bc2357c0f580450b1e1634027404b97da011400285df0b1e17842c685910bba1eac4c4811b03d61d44029804e808b0124022807f000a163c2f0858d0bba04941898278808b16440038523008a10f402a89c100961c9202ac0550bbe17842c887ab0236028202ac3310096014c48e8045087a164400385230bbe2704197848d10610116022804b8b22177c2f08058808b011419780550b1a16441fc804500aa1644035804b00ea27d44b880ab10f101d62c883a508ce21e2025c0530b22001c2c7858d123a012c350883080d716440358467079221e2035c32913c9011602a8591000e163c3fd83eb00d627bc4fe89f5008a25c44f2887905e202e448e80ad018101162c883eb0b1e27d44b8887905ba0112035c08306d20e4202ac5df09121b3c2434049809201542c68591066228b44e840558a8e015401089c880ab27343fd8ddf0612271a024c5470bbe012419880551392133c18d868f001a134c244405580920cc43fd89cd0b1e1644184825f138d01262ef848d12c6121403f837500aa012402b4061861e) (ReplayFast.packedGroup 6 0x1c6000820a80df2fac016406d800219ba035c3f3005901a62d6802c80cf16ac016406387e200b202cc0011079014e000829a80a300040af404f8b7e00b2026c3330059011600087c2806b0004429403380061d2a018c001052d006e00d84848027004c5818031174a033c0688acf0c862a9a018c331002625ac01e803f154e002402d80c30099004e01689cf00622fb401983f3002500ce000802d17da2d046d181610256139c0bb4031999e048c5f68aa7159e03341988ba4802700b45d2836100262a9c40a8acf019e333c581401381a203345818123159d001e6218012800700b4274887b000200b4277883b027a02a40c38031183a08fa000c02d000616fc0168007000600cc0008958806700b40038033016a0124001806518861b3c01f803d15462a9c02f800d00960bfc5524033805a0194003800300f60fda003c02d00060fc4621802d00060fc401985db006a001a021cd4f0f4500d60168033000632b41f8896b0e3d00ce0168003145616fc01981f10582036c15c4033805a10ec13e800307e209da011c0ab03a201a200fc02d09c60c0a00cc02d09de00b4274896b017a00b462183b30876069c00c8003086e057c00f800503c200fc02d805f1346027c4f180230322093c385803112ee01ac0658abe804728a44978035138500662f385e301c9001e00185bf03e210146af818517da25ac01f81f714561eac01e81e7057e016c02f82c11272002c00486bd190e0ed460987f5000e00cc384870b09b2280a000c07b0046013c028800100f6008c00c8045000605a40c88979008a0bac02180550259014603d8023009e00542ec85cb18be2fb401f809d0911013e03380448047029401186e702ae26c44c44023815207c4011404d959e032c581404b86121fea023c30d0ff501061f087fa806b0c2c3fd403187aa1fea017c2f90ff5009621a8802803f10cc401401b8862200a00ac5cf1005000607a8000800b004400288048027200c4b587f8800b00b400a8013000a13a400d863b0ef5006e3c08183028d0016002871d100100560168011002620142d4819a8027004c01a800502fa007a009c0130fde011c00f401389d2007c01787f3002220142d480110092001427484ef003e00bc0098015118610f43fd8789067629dc34d86b90c3e2f242b4809a802b1fcc402820b06d6236435c861f0d6e183c0c887fb047215a42f78691107610ec17c81550289004e024883c800b007c027804900e20014009802f09e1004e00a85cb002603bc02782808027014402780710b62012400885cb097a1e6c01280131052006c0c380310096351419340138b96004402485b1009e01c40288005097a265455980250f3610f414180130b8e1fec1cb86571096171c1cb80ae8027171c2e58011009216c4027807100a212f44ca8ab3004a1e6c141801318f10096162871b0062012a009c7a7041628c4385400580a213bc0278071000a0164024807d0026236435c861f00990056028804f00e2108c02084ef002a0094002404d847e02a401140418bc6013c09a85b1002201044ca8ab3097a0a4c02984d700c60134040855480c70044117886680a70044600808e8083013c2d880510082012403884f10b7e06640c883e30022172c2a481f302be06d414985fb01ae24a401981a5157101062d8804907c6013c038801100a6151c3fd819109e2000c0af81f7125200fc01e896b0112016c004870b01c60102029c4230bc601440278071026a16c40088ab3097a10f402984330956300467d40538ff60d6403180530035018e05a815f072e25e453f40538b8e14440b9883b1a8e21e2028c04f026a16c428b852f03fa230c5f082810126104c06a404f809e16c400f404f803e00b427787fb0022012404c80df07c620141f3815f009e0e5c0288826809f13bc3fd804f0e31014617c8b010b7e2c2a025c43307320cf4074402580b231e200fc011005a007c01284a3009632dc5f5404b84de009601685a9004a13bc00f80110b960144029828f1832116446184bd0a8a1af40738133000616fc274849903222f4c6af896b00962894019870280a7000c2df85a90022307c53e80fc80a3000c02f8cb6804b00b4032806d0005007e01684ef005a16a40fa802d0b52135c0128051183e007c60c88fc803f01b4024802d0b7e014460f80250b52007c03784e9073210cc20f80b900a604841a4405384fa04cc1604051804a00b400f806f0b5213a402485cb00da0e64219841f017203bc0fb80fe804b012401685a9003e01bc34887fb00c6014c26b84e90022016c2618b1b026211541ec8a73058a0bac165841d086a02c40c88c9502fe0094179805080df16a42e5810102d901b600883f680cb13bc0164063805a13bc3d580531312042401681030446152416c4053803e00b42d48975001610a2028c73b0e821c441018742803f00b42d484d70b96145c29788c30dfe115400f867f066a04341068413082a0484041808a803f00b42d488c308aa1bfc26b858500a2043404681210456007c00185bf142d014601685a91186115437f85170b961ad402880b311f9014601685a90a5e145c0088918809b11f46c5404989c600b2008c011005900c61ce80d8800301b4000827b0452147c09240018a3e01bc114827b00020054049807701910006000832f19e1000627284f304f6))) (q (ReplayFast.packedGroup 4 0x465c4804b17150006007806b00222fb401f8c490002005a007cc5f00920194014801300ca007c0398021005e003c04c877300e2006c0ce4021964a011c0308b21187a2c7a00dc43d088a006a00fc0650092317c0098021003e01f2010c099006200840144031804e13140ca40219312041424e400f80ca0084007804d00ce01f2010c00f0042154c00940218092003c00fc061008e0204620803b174e2e42007c00f00ce0132007c09900ca01bc010803511be0134014857b0aee15e403487ed19a62394341801f006e086c3d780bf001e00c403a884900f20c8c0094037809a01bc01088df00d21fb43bc86530c7e061c0d94021804200dc02e8065009a01a40de4037804206b4017c0690099008602b81a300de02640328c5f009a00a403487eb008a00bc0c3863b0eea147c2aa8021006e2c8403689bb014500a60148c5f002607dc0238061009a01a40378b91003e282c03d402980920264032804d00d201f402185470042094c0098b9d00962e4c01484c5032a20aa03ec0650aa6004c0408c4100762e4c006804b0601010e5d4806500de262462f85550a3e062410e8517008501ee0238b9106e60dc45ca890f08ca225a03ccb8b008e2e3a000c00100f21f4a000c00100fd01e60008bac805b2b2c0164077904a00b203ac0010f75) (q (ReplayFast.packedGroup 3 0x2644038001100202ac00580650055002e0c381de801301940204007802a001a002c42f027a008a000c065000200640a24001809e00140248065000200fc01e805d00b6002c00481a90186014c130400180720002003c02500ed00060248001000e0264002800f0d9e004c6af899f180e002c00681ab00ca32dc02e805b00be312405d82ff00221dcc590804b163d001e04c8d5f004e06443de827f05850006000800f002e018c0288049131225ac6d9803f0f5600f4367800700ba016c02f80091b6213640d687f500ae1c4c57e81b11405004602b81a3001e098c0088245014e00b400e8acc802f019400083f7001d) (ReplayFast.packedGroup 2 0xca0264024800b0002001402a800301560024003800b13b61e0a004c0ab000a109c01540058016209a000c00110f9000e00080050012000c21780ad0055002600580490e850016005800500921d9a002c00100660014005804900b1001600480048017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21788 : (runProg 6 (evenMask 217) (s21788,get4 s21788 0) p21788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h38 h64 h68 h76 h84 h90 h93 h102 h107 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4377 u29 29) u38 38) u93 93) u102 102)
  have u67 := (R (R (R (R Z4378 u29 29) u38 38) u93 93) u102 102)
  have u5 := (R (R (R (R Z4379 u29 29) u38 38) u93 93) u102 102)
  have u69 := (R (R (R (R Z4380 u29 29) u38 38) u93 93) u102 102)
  have u12 := (R (R (R (R (R Z4815 u29 29) u38 38) u76 76) u93 93) u102 102)
  have u20 := (R (R (R (R (R Z5104 u29 29) u38 38) u84 84) u93 93) u102 102)
  have u43 := (R (R (R (R (R Z5533 u29 29) u38 38) u93 93) u102 102) u107 107)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s21788 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5532 u29 29) u38 38) u93 93) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z6884,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,(R Z3260 u128 128)⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z5715 u38 38) u102 102),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z7083,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2495,Z3663⟩,⟨⟨Z691,Z6080,Z691,Z691⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7446 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2757,Z4924⟩,⟨⟨Z864,Z6380,Z864,Z864⟩,⟨(R Z2055 u56 56),Z7714,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2959 121),(R (R Z5229 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5565 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1210,(R Z6907 u28 28),Z1210,Z1210⟩,Z2347,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R Z5746 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1614,(R Z7128 u28 28),Z1614,Z1614⟩,(R u121 Z2544 121),Z3737⟩,⟨⟨(R u7 Z720 7),Z6160,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1856 116),(R Z7524 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z2816 126),(R (R Z4975 u29 29) u93 93)⟩,⟨⟨(R u20 Z924 20),Z6452,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u121 Z2128 121),(R Z7753 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3031 57),(R (R Z5266 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5606 u38 38) u102 102),Z247,Z247⟩,⟨Z1341,Z6955,Z1341,Z1341⟩,Z2404,Z3517⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5817,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1658 u128 128),(R Z7217 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2632,Z3805⟩,⟨⟨Z773,Z6236,Z773,Z773⟩,⟨Z1911,Z7553,Z1911,Z1911⟩,Z2869,(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6524,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,(R u43 Z2210 43),(R Z3120 u128 128),(R (R Z5430 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5665,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1388,Z7044,Z1388,Z1388⟩,(R Z2453 u107 107),Z3611⟩,⟨⟨Z629,Z5858,Z629,Z629⟩,⟨(R Z1735 u38 38),Z7293,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2695 116),Z3864⟩,⟨⟨(R Z809 u76 76),Z6308,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1997 7),Z7600,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2943 57),Z5038⟩,⟨⟨Z1123,Z6592,Z1123,Z1123⟩,(R u12 Z2257 12),(R u126 Z3206 126),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z5537 u29 29) u38 38) u93 93) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),Z6888,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2308,Z3319⟩,⟨⟨(R u71 Z370 71),(R (R Z5728 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1579 u29 29),Z7087,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R Z2504 u128 128),Z3690⟩,⟨⟨Z700,Z6108,Z700,Z700⟩,⟨Z1819,Z7457,Z1819,Z1819⟩,Z2767,Z4930⟩,⟨⟨(R u26 Z882 26),Z6400,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u120 Z2073 120),(R Z7733 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2963 121),(R (R Z5236 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5573 u29 29) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u120 Z1223 120),Z6924,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 Z2358 62),Z3433⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z5762,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1633,(R Z7133 u28 28),Z1633,Z1633⟩,Z2560,Z3760⟩,⟨⟨(R u71 Z736 71),Z6180,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z7530 u28 28),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R Z2848 u56 56),Z4983⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6468,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2159 u58 58),(R Z7765 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u121 Z3045 121),Z5293⟩⟩,⟨⟨⟨(R Z273 u38 38),Z5631,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1363 u28 28),(R Z6972 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2429,Z3546⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z5830,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u1 Z1672 1),(R Z7248 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2642 116),Z3823⟩,⟨⟨Z778,Z6252,Z778,Z778⟩,⟨(R (R Z1922 u69 69) u102 102),Z7563,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),(R Z6542 u28 28),(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,(R u43 Z2245 43),(R u62 (R u57 Z3130 57) 62),(R (R Z5456 u38 38) u102 102)⟩⟩,⟨⟨⟨Z334,Z5688,Z334,Z334⟩,⟨Z1392,(R Z7058 u28 28),Z1392,Z1392⟩,Z2463,Z3619⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6030,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1758,Z7300,Z1758,Z1758⟩,(R u120 (R u116 Z2703 116) 120),Z3874⟩,⟨⟨(R u1 Z817 1),Z6324,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2013 71),Z7639,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2947 57),Z5043⟩,⟨⟨Z1127,Z6636,Z1127,Z1127⟩,(R u12 Z2261 12),(R (R u126 Z3210 126) u128 128),Z5497⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5545 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1172 71),Z6892,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2318,Z3333⟩,⟨⟨(R u1 Z398 1),(R (R Z5733 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,Z7091,Z1597,Z1597⟩,(R u57 Z2509 57),Z3707⟩,⟨⟨Z704,Z6120,Z704,Z704⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z7491 u28 28),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,(R u62 Z2777 62),(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6412 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2078 u102 102),(R Z7741 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5247 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5580 u29 29) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6936 u28 28),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R u126 Z2377 126),Z3446⟩,⟨⟨Z484,Z5772,Z484,Z484⟩,⟨Z1638,Z7141,Z1638,Z1638⟩,(R (R Z2584 u52 52) u58 58),Z3776⟩,⟨⟨(R u71 Z745 71),(R Z6194 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7535,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u120 Z2854 120),Z4989⟩,⟨⟨(R u20 Z971 20),Z6484,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2185,Z7772,Z2185,Z2185⟩,(R u121 Z3057 121),Z5308⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5639,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1372,(R Z6992 u28 28),Z1372,Z1372⟩,Z2437,Z3566⟩,⟨⟨(R u12 Z559 12),Z5838,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1698 65),(R Z7253 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2646 116),Z3835⟩,⟨⟨Z794,Z6272,Z794,Z794⟩,⟨(R u7 Z1984 7),(R Z7589 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2920 120),Z5019⟩,⟨⟨Z1082,(R Z6554 u28 28),Z1082,Z1082⟩,(R u43 (R u12 Z2249 12) 43),(R u62 Z3181 62),(R (R Z5462 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5701,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7063,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R Z2480 u64 64),Z3635⟩,⟨⟨Z654,Z6044,Z654,Z654⟩,⟨Z1762,(R Z7322 u28 28),Z1762,Z1762⟩,(R u116 (R Z2716 u84 84) 116),Z3878⟩,⟨⟨(R u65 Z845 65),Z6334,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2021 71),Z7682,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2951 121),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨(R u7 Z1135 7),Z6664,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2282,(R Z3233 u64 64),(R (R Z5513 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5559 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1182,Z6896,Z1182,Z1182⟩,Z2342,Z3375⟩,⟨⟨(R u65 Z422 65),(R (R Z5739 u38 38) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1602 u93 93),Z7107,(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2535 121),Z3716⟩,⟨⟨(R u7 Z713 7),Z6136,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u68 Z1851 68),Z7515,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u126 Z2803 126),(R (R (R (R Z4968 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6432,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7748 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5261 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z5591,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6941,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2390 126),Z3505⟩,⟨⟨(R Z491 u90 90),Z5781,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1654 u128 128),(R Z7192 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2599 116),Z3783⟩,⟨⟨(R u71 Z751 71),Z6212,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1894 u5 5) u38 38),Z7543,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u120 Z2860 120),Z4995⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z6500,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R u43 Z2194 43),Z7787,(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5425 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5656 u38 38) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1377,(R Z7000 u28 28),Z1377,Z1377⟩,(R Z2449 u107 107),Z3572⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5846,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u65 Z1704 65),Z7260,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2656,Z3860⟩,⟨⟨Z804,Z6292,Z804,Z804⟩,⟨(R u7 Z1992 7),(R Z7593 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57),Z5032⟩,⟨⟨Z1105,Z6576,Z1105,Z1105⟩,Z2253,(R u126 Z3198 126),Z5471⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z5710 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7074,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2485,Z3649⟩,⟨⟨Z680,Z6060,Z680,Z680⟩,⟨(R u43 Z1773 43),Z7408,(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2732,Z3883⟩,⟨⟨(R u65 Z853 65),Z6356,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,(R Z7693 u28 28),Z2030,Z2030⟩,(R u121 Z2955 121),(R (R Z5223 u29 29) u93 93)⟩,⟨⟨(R u7 Z1143 7),Z6680,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2291 u76 76) u107 107),Z3256,(R (R Z5520 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z5534 u29 29) u38 38) u93 93) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1158 71),Z6885,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2297,(R Z3261 u128 128)⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R Z5716 u38 38) u102 102),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1553,Z7084,Z1553,Z1553⟩,Z2498,Z3666⟩,⟨⟨Z692,Z6092,Z692,Z692⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7448 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2758,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6384,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R Z2056 u38 38) u56 56),Z7717,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u121 Z2960 121),(R (R Z5230 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5568 u29 29) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u120 Z1212 120),Z6908,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2348,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5748 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7129 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2550 121),Z3754⟩,⟨⟨(R u7 Z722 7),Z6168,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u68 Z1857 68),(R Z7526 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2825,(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R u20 Z926 20),(R Z6456 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2131 u107 107),(R Z7755 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5267 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5607 u38 38) u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1352,Z6956,Z1352,Z1352⟩,(R u43 Z2407 43),Z3519⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z5819,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1659,Z7218,Z1659,Z1659⟩,(R Z2634 u52 52),Z3820⟩,⟨⟨Z774,Z6240,Z774,Z774⟩,⟨(R (R Z1919 u69 69) u102 102),Z7557,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z2877,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R Z1072 u69 69),Z6532,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2242,Z3124,Z5442⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1389,Z7049,Z1389,Z1389⟩,Z2454,Z3613⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5859,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1740,(R Z7297 u28 28),Z1740,Z1740⟩,(R u120 (R u116 Z2697 116) 120),Z3866⟩,⟨⟨(R Z810 u76 76),(R Z6310 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u71 Z2007 71),Z7601,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2944 57),Z5040⟩,⟨⟨Z1124,Z6600,Z1124,Z1124⟩,(R u12 Z2258 12),(R u126 Z3207 126),Z5490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5538 u29 29) u38 38) u93 93) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z6889,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2310,Z3320⟩,⟨⟨Z387,(R (R Z5730 u38 38) u102 102),Z387,Z387⟩,⟨Z1586,Z7088,Z1586,Z1586⟩,(R Z2505 u128 128),Z3691⟩,⟨⟨Z701,Z6112,Z701,Z701⟩,⟨Z1820,Z7470,Z1820,Z1820⟩,Z2769,Z4931⟩,⟨⟨Z897,Z6404,Z897,Z897⟩,⟨Z2074,(R Z7734 u28 28),Z2074,Z2074⟩,(R u121 Z2964 121),Z5240⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5576 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 Z1224 120),Z6925,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 Z2360 62),Z3437⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z5766,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1634,Z7137,Z1634,Z1634⟩,Z2579,Z3762⟩,⟨⟨(R u71 Z739 71),Z6184,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1861 116),Z7531,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2851,Z4985⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6472,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2161 u58 58),(R Z7767 u28 28),(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u121 Z3046 121),Z5296⟩⟩,⟨⟨⟨Z287,Z5632,Z287,Z287⟩,⟨(R Z1364 u28 28),Z6978,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2430,Z3550⟩,⟨⟨(R u12 Z547 12),Z5831,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u1 Z1674 1),(R Z7249 u28 28),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2643 116),Z3824⟩,⟨⟨Z782,(R Z6256 u28 28),Z782,Z782⟩,⟨(R Z1923 u69 69),(R Z7568 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u120 Z2914 120),Z5015⟩,⟨⟨Z1076,(R Z6548 u28 28),Z1076,Z1076⟩,(R u43 (R u12 Z2246 12) 43),(R u126 (R u121 Z3151 121) 126),(R (R Z5457 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5691,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,Z7059,Z1393,Z1393⟩,Z2472,Z3620⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6032,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨(R Z1759 u102 102),Z7302,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u120 (R u116 Z2704 116) 120),Z3875⟩,⟨⟨(R u1 Z823 1),Z6328,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),(R Z7645 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u57 Z2948 57) u58 58),Z5045⟩,⟨⟨Z1128,Z6644,Z1128,Z1128⟩,(R u12 Z2262 12),Z3211,Z5498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5546 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1174 71),Z6893,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2323,Z3337⟩,⟨⟨(R u65 Z415 65),(R (R Z5734 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,Z7092,Z1598,Z1598⟩,(R u57 Z2512 57),Z3708⟩,⟨⟨Z705,Z6124,Z705,Z705⟩,⟨(R u116 Z1847 116),(R Z7502 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u62 Z2781 62),Z4959⟩,⟨⟨(R Z913 u84 84),Z6416,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7744 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3018,Z5248⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5582 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1276 121),Z6937,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2380 126),Z3447⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5773,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1640,Z7155,Z1640,Z1640⟩,(R (R Z2586 u52 52) u58 58),Z3778⟩,⟨⟨(R u71 Z746 71),(R Z6196 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1885,Z7539,Z1885,Z1885⟩,(R u120 Z2855 120),Z4990⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z6492,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z2186,Z7777,Z2186,Z2186⟩,(R u121 Z3059 121),(R (R Z5418 u29 29) u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5646,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1373,(R Z6994 u28 28),Z1373,Z1373⟩,Z2441,Z3568⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z5841,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1700 65),(R Z7256 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2647 116),Z3854⟩,⟨⟨Z798,Z6276,Z798,Z798⟩,⟨(R u7 Z1986 7),(R Z7590 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R u116 Z2923 116) 120),Z5020⟩,⟨⟨Z1088,(R Z6556 u28 28),Z1088,Z1088⟩,(R u43 Z2250 43),(R u62 Z3191 62),(R (R Z5463 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5703,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1443 u76 76) u90 90),Z7064,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2481,Z3642⟩,⟨⟨Z657,Z6048,Z657,Z657⟩,⟨(R Z1763 u102 102),(R Z7401 u28 28),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2719,Z3879⟩,⟨⟨(R u65 Z847 65),Z6338,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),Z7684,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2952 121),Z5216⟩,⟨⟨(R u7 Z1137 7),Z6672,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2285,(R Z3234 u64 64),(R (R Z5515 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5560 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1193 20),Z6897,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2344,Z3380⟩,⟨⟨(R u65 Z424 65),(R (R Z5741 u38 38) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1603 u93 93),Z7114,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u121 Z2538 121),Z3718⟩,⟨⟨(R u7 Z714 7),Z6148,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 Z1852 116),Z7518,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 Z2807 126),(R (R Z4971 u29 29) u93 93)⟩,⟨⟨(R u20 Z919 20),Z6436,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u121 Z2117 121),(R Z7749 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57),(R (R Z5262 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z5598 u38 38) u102 102),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6942,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u126 Z2393 126),Z3509⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5782,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1655 u128 128),(R Z7205 u28 28),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u116 Z2602 116),Z3784⟩,⟨⟨Z758,Z6216,Z758,Z758⟩,⟨(R Z1897 u5 5),Z7547,(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2862,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z6508,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u43 Z2196 43),Z7791,(R u43 Z2196 43),(R u43 Z2196 43)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5426 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5659 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1378,Z7005,Z1378,Z1378⟩,(R Z2450 u107 107),Z3575⟩,⟨⟨(R Z621 u5 5),Z5848,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1712,Z7261,Z1712,Z1712⟩,Z2658,Z3861⟩,⟨⟨(R Z805 u76 76),Z6296,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1993 7),(R Z7594 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57),Z5035⟩,⟨⟨Z1108,Z6580,Z1108,Z1108⟩,Z2254,(R u126 Z3199 126),Z5483⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z5711 u38 38) u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1541 126),Z7075,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2487,Z3656⟩,⟨⟨Z681,(R Z6062 u28 28),Z681,Z681⟩,⟨(R Z1788 u3 3),(R Z7413 u28 28),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2735,Z3884⟩,⟨⟨(R u65 Z854 65),Z6360,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u38 38),(R Z7694 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2956 121),(R (R (R (R Z5224 u29 29) u38 38) u93 93) u102 102)⟩,⟨⟨(R u7 Z1145 7),Z6688,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2292 u76 76) u107 107),Z3257,(R (R (R (R Z5521 u29 29) u38 38) u93 93) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z5535 u29 29) u38 38) u93 93) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1161 71),Z6886,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2299,Z3263⟩,⟨⟨(R u71 Z368 71),(R (R Z5725 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1560,(R Z7085 u28 28),Z1560,Z1560⟩,(R Z2501 u128 128),Z3670⟩,⟨⟨Z693,Z6100,Z693,Z693⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7449 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2761,Z4927⟩,⟨⟨(R u20 Z877 20),Z6386,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u120 Z2062 120),Z7727,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2961 121),(R (R Z5231 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5571 u29 29) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u120 Z1217 120),(R Z6922 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u62 Z2351 62),Z3388⟩,⟨⟨Z440,(R (R Z5749 u38 38) u102 102),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7130 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2551 121),Z3756⟩,⟨⟨(R u7 Z723 7),Z6172,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1858 116),(R Z7527 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2836,(R (R Z4978 u29 29) u93 93)⟩,⟨⟨(R Z943 u3 3),Z6460,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2151,(R Z7759 u28 28),Z2151,Z2151⟩,(R u57 Z3033 57),Z5287⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z5613,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1358,(R Z6961 u28 28),Z1358,Z1358⟩,(R u43 Z2413 43),Z3522⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5827,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1663 1),Z7239,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2637 u52 52),Z3821⟩,⟨⟨(R u12 Z775 12),Z6244,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1920 u69 69) u102 102),Z7558,(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),(R Z6536 u28 28),(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,(R u43 Z2243 43),(R u62 (R u57 Z3125 57) 62),Z5452⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1390,Z7050,Z1390,Z1390⟩,Z2459,Z3615⟩,⟨⟨(R Z647 u69 69),Z5865,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1746,Z7298,Z1746,Z1746⟩,(R u120 (R u116 Z2698 116) 120),Z3868⟩,⟨⟨Z811,(R Z6312 u28 28),Z811,Z811⟩,⟨(R u71 Z2010 71),Z7627,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2945 57),Z5041⟩,⟨⟨Z1125,Z6614,Z1125,Z1125⟩,Z2259,(R u126 Z3208 126),Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5540 u29 29) u38 38) u93 93) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z6890,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2313,Z3321⟩,⟨⟨(R u1 Z389 1),(R (R Z5731 u38 38) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1588,Z7089,Z1588,Z1588⟩,(R Z2506 u128 128),Z3694⟩,⟨⟨Z702,Z6114,Z702,Z702⟩,⟨Z1823,Z7473,Z1823,Z1823⟩,Z2770,Z4933⟩,⟨⟨Z909,Z6408,Z909,Z909⟩,⟨(R u120 Z2075 120),(R Z7736 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u126 (R u121 Z2992 121) 126),Z5241⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5577 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 Z1228 120),Z6927,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 Z2364 62),Z3441⟩,⟨⟨(R u26 Z459 26),Z5768,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1635,Z7138,Z1635,Z1635⟩,(R (R Z2581 u52 52) u58 58),Z3763⟩,⟨⟨(R u71 Z740 71),Z6188,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u68 Z1862 68),Z7532,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 Z2852 120),Z4986⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6476,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2164,Z7769,Z2164,Z2164⟩,(R u121 Z3048 121),Z5301⟩⟩,⟨⟨⟨Z290,Z5633,Z290,Z290⟩,⟨(R Z1365 u28 28),(R Z6982 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2431,Z3563⟩,⟨⟨(R u12 Z550 12),Z5833,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u65 Z1689 65),(R Z7250 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2644 116),Z3830⟩,⟨⟨Z787,Z6260,Z787,Z787⟩,⟨Z1977,(R Z7578 u28 28),Z1977,Z1977⟩,(R u120 (R u116 Z2916 116) 120),Z5016⟩,⟨⟨Z1077,(R Z6550 u28 28),Z1077,Z1077⟩,(R u43 Z2247 43),(R u126 (R u121 Z3155 121) 126),(R (R Z5458 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5692,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,Z7060,Z1427,Z1427⟩,(R Z2475 u64 64),Z3632⟩,⟨⟨Z652,Z6036,Z652,Z652⟩,⟨(R Z1760 u102 102),Z7303,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u116 Z2706 116),Z3876⟩,⟨⟨(R u65 Z840 65),Z6330,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2018 71),(R Z7648 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2949 121),Z5050⟩,⟨⟨Z1129,Z6652,Z1129,Z1129⟩,Z2279,Z3231,Z5502⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5547 u29 29) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1175 71),Z6894,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2332,Z3372⟩,⟨⟨(R u65 Z418 65),(R (R Z5736 u38 38) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1600 u93 93),(R Z7097 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u57 Z2515 57),Z3713⟩,⟨⟨(R u7 Z707 7),(R Z6130 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u68 Z1848 68),Z7508,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u62 Z2790 62),Z4964⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6424,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),(R Z7745 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3019 57),(R (R Z5258 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5583 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1277 121),Z6938,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2384 126),Z3469⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5775,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1644,Z7167,Z1644,Z1644⟩,(R u116 Z2589 116),Z3780⟩,⟨⟨(R u71 Z748 71),Z6200,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1888,Z7541,Z1888,Z1888⟩,(R u120 Z2856 120),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z6494 u28 28),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨Z2187,Z7778,Z2187,Z2187⟩,Z3071,(R (R (R (R Z5420 u29 29) u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5648,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1375,(R Z6996 u28 28),Z1375,Z1375⟩,Z2443,Z3569⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),Z5842,(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨(R u65 Z1701 65),Z7257,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2649 116),Z3858⟩,⟨⟨Z799,Z6280,Z799,Z799⟩,⟨(R u7 Z1987 7),(R Z7591 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u120 Z2928 120) u128 128),Z5029⟩,⟨⟨Z1103,(R Z6558 u28 28),Z1103,Z1103⟩,(R u43 (R u12 Z2251 12) 43),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5467⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5707,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7072 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2482,Z3644⟩,⟨⟨Z663,Z6052,Z663,Z663⟩,⟨(R Z1764 u102 102),Z7405,(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2723,Z3880⟩,⟨⟨(R u65 Z849 65),Z6340,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R Z7690 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2953 121),Z5221⟩,⟨⟨(R u7 Z1139 7),Z6674,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2289 u107 107),Z3254,(R (R Z5516 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5561 u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1194 20),Z6898,(R u20 Z1194 20),(R u20 Z1194 20)⟩,Z2345,Z3382⟩,⟨⟨(R u65 Z427 65),(R (R Z5742 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u93 93),Z7119,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 Z2541 121),Z3733⟩,⟨⟨(R u7 Z716 7),Z6154,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u68 Z1853 68),(R Z7522 u28 28),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4972 u29 29) u93 93)⟩,⟨⟨(R u20 Z921 20),Z6440,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u121 Z2119 121),(R Z7750 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57),(R (R Z5263 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z5603 u38 38) u102 102),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6949 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2401,Z3510⟩,⟨⟨Z493,Z5784,Z493,Z493⟩,⟨(R Z1656 u128 128),Z7206,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2611,Z3789⟩,⟨⟨(R u12 Z770 12),Z6224,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1908,Z7548,Z1908,Z1908⟩,Z2865,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z1053,Z6512,Z1053,Z1053⟩,⟨(R u43 Z2198 43),Z7829,(R u43 Z2198 43),(R u43 Z2198 43)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5427 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5661 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1384,Z7018,Z1384,Z1384⟩,Z2451,Z3608⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5852,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨Z1726,Z7274,Z1726,Z1726⟩,Z2665,Z3862⟩,⟨⟨(R Z806 u76 76),Z6300,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1995 7),(R Z7596 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2941 57),Z5036⟩,⟨⟨Z1119,Z6584,Z1119,Z1119⟩,(R u12 Z2255 12),(R u126 Z3204 126),Z5486⟩⟩,⟨⟨⟨(R u71 Z364 71),(R (R Z5712 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1542 126),Z7077,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2489,Z3658⟩,⟨⟨Z682,(R Z6064 u28 28),Z682,Z682⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7434 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2740,Z3886⟩,⟨⟨(R u65 Z856 65),(R Z6362 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7696 u28 28),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z2957 121),(R (R Z5225 u29 29) u93 93)⟩,⟨⟨(R u7 Z1146 7),Z6690,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2293 u76 76) u107 107),(R Z3258 u128 128),(R (R Z5522 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R (R Z5536 u29 29) u38 38) u93 93) u102 102),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1163 71),Z6887,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2304,Z3318⟩,⟨⟨(R u71 Z369 71),(R (R Z5726 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1574 u29 29),Z7086,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2503 u128 128),Z3689⟩,⟨⟨Z699,Z6104,Z699,Z699⟩,⟨Z1818,(R Z7450 u28 28),Z1818,Z1818⟩,Z2766,Z4929⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z6392,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u120 Z2064 120),Z7729,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2962 121),(R (R Z5234 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5572 u29 29) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1222,Z6923,Z1222,Z1222⟩,(R u62 Z2354 62),Z3390⟩,⟨⟨(R u12 Z444 12),(R (R Z5752 u38 38) u102 102),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7132 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2556,Z3759⟩,⟨⟨(R u71 Z733 71),Z6176,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u68 Z1859 68),(R Z7528 u28 28),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2839,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6464,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2157 u58 58),(R Z7763 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u57 (R u43 Z3034 43) 57),Z5292⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z5625,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1359,Z6962,Z1359,Z1359⟩,Z2425,Z3524⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z5828,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1666 1),Z7247,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u116 Z2640 116),Z3822⟩,⟨⟨(R u12 Z777 12),Z6248,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1921 u69 69) u102 102),Z7561,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),(R Z6538 u28 28),(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,(R u43 Z2244 43),(R u62 (R u57 Z3129 57) 62),(R (R Z5454 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5671,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1391,Z7054,Z1391,Z1391⟩,Z2461,Z3616⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5868,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1752,Z7299,Z1752,Z1752⟩,(R u116 Z2700 116),Z3873⟩,⟨⟨(R u1 Z814 1),Z6316,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2012 71),(R Z7633 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2946 57),Z5042⟩,⟨⟨Z1126,Z6632,Z1126,Z1126⟩,(R u12 Z2260 12),(R u126 Z3209 126),Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z5541 u29 29) u38 38) u93 93) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1171 71),(R Z6891 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2316,Z3326⟩,⟨⟨(R u1 Z392 1),(R (R Z5732 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1589,Z7090,Z1589,Z1589⟩,Z2507,Z3696⟩,⟨⟨Z703,Z6116,Z703,Z703⟩,⟨Z1829,Z7483,Z1829,Z1829⟩,Z2772,Z4936⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6410 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 Z2076 120),(R Z7737 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u126 (R u121 Z2996 121) 126),Z5243⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5579 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1229 u84 84),Z6928,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2367 62),Z3443⟩,⟨⟨Z473,Z5770,Z473,Z473⟩,⟨Z1637,Z7140,Z1637,Z1637⟩,(R (R Z2582 u52 52) u58 58),Z3775⟩,⟨⟨(R u71 Z742 71),Z6192,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7534,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u120 Z2853 120),Z4987⟩,⟨⟨(R Z969 u67 67),Z6480,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2183,Z7771,Z2183,Z2183⟩,(R u121 Z3055 121),Z5306⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5636,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1370,Z6988,Z1370,Z1370⟩,Z2435,Z3564⟩,⟨⟨(R u12 Z553 12),Z5834,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u65 Z1692 65),(R Z7252 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2645 116),Z3833⟩,⟨⟨Z788,Z6268,Z788,Z788⟩,⟨(R u7 Z1981 7),(R Z7588 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 (R u116 Z2917 116) 120),Z5017⟩,⟨⟨Z1079,(R Z6552 u28 28),Z1079,Z1079⟩,(R u43 Z2248 43),(R u126 (R u121 Z3156 121) 126),(R (R Z5460 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5700,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7061,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2477 u64 64),Z3633⟩,⟨⟨Z653,Z6040,Z653,Z653⟩,⟨(R Z1761 u102 102),Z7316,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u120 (R u116 Z2709 116) 120),Z3877⟩,⟨⟨(R u65 Z843 65),Z6332,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2019 71),(R Z7651 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2950 121),Z5052⟩,⟨⟨(R u7 Z1132 7),Z6656,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2280,(R Z3232 u64 64),(R (R (R (R Z5510 u29 29) u38 38) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5550 u29 29) u93 93),Z35,Z35⟩,⟨Z1177,Z6895,Z1177,Z1177⟩,Z2336,Z3373⟩,⟨⟨(R u65 Z421 65),(R (R Z5737 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1601 u93 93),Z7098,(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u57 Z2518 57),Z3715⟩,⟨⟨(R u7 Z710 7),(R Z6132 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1849,(R Z7512 u28 28),Z1849,Z1849⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4966 u29 29) u93 93)⟩,⟨⟨(R Z915 u90 90),Z6428,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7747 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u57 Z3020 57),(R (R Z5260 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z5586 u29 29) u93 93),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6939,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u126 Z2386 126),Z3500⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5777,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1649,Z7188,Z1649,Z1649⟩,(R u116 Z2590 116),Z3782⟩,⟨⟨(R u71 Z749 71),Z6208,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1893 u5 5) u38 38),Z7542,(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u120 Z2859 120),Z4992⟩,⟨⟨(R Z1046 u5 5),(R Z6496 u28 28),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2188,Z7781,Z2188,Z2188⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5423 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5653 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1376,(R Z6997 u28 28),Z1376,Z1376⟩,(R Z2448 u107 107),Z3570⟩,⟨⟨Z599,Z5845,Z599,Z599⟩,⟨(R u65 Z1703 65),Z7258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3859⟩,⟨⟨Z800,Z6284,Z800,Z800⟩,⟨(R u7 Z1990 7),(R Z7592 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2938 57),Z5031⟩,⟨⟨Z1104,(R Z6568 u28 28),Z1104,Z1104⟩,(R u43 (R u12 Z2252 12) 43),(R u126 Z3197 126),Z5468⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5709 u38 38) u102 102),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7073,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2484,Z3645⟩,⟨⟨Z679,Z6056,Z679,Z679⟩,⟨Z1765,Z7407,Z1765,Z1765⟩,Z2729,Z3881⟩,⟨⟨(R u65 Z851 65),Z6348,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2024,(R Z7692 u28 28),Z2024,Z2024⟩,(R u121 Z2954 121),(R (R Z5222 u29 29) u93 93)⟩,⟨⟨(R u7 Z1141 7),Z6678,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2290 u76 76) u107 107),Z3255,(R (R Z5517 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5562 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1206 u56 56),Z6900,(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2346,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R Z5745 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,Z7124,Z1606,Z1606⟩,(R u121 Z2542 121),Z3735⟩,⟨⟨(R u7 Z719 7),Z6155,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z7523 u28 28),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4974 u29 29) u93 93)⟩,⟨⟨(R u20 Z922 20),Z6448,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u121 Z2126 121),(R Z7751 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5264 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z5604 u38 38) u102 102),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6950,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R u43 Z2402 43),Z3512⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5788,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨(R Z1657 u128 128),Z7211,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2613,Z3801⟩,⟨⟨(R u12 Z771 12),Z6232,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1909,Z7549,Z1909,Z1909⟩,Z2866,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨Z1056,Z6516,Z1056,Z1056⟩,(R u43 Z2207 43),(R u116 Z3117 116),(R (R Z5429 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5662 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,Z7039,Z1386,Z1386⟩,(R Z2452 u107 107),Z3610⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5856,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R Z1734 u38 38),Z7287,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u120 (R u116 Z2693 116) 120),Z3863⟩,⟨⟨(R Z807 u76 76),Z6304,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1996 7),Z7598,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2942 57),Z5037⟩,⟨⟨Z1121,Z6588,Z1121,Z1121⟩,Z2256,(R u126 Z3205 126),Z5487⟩⟩,⟨⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z5713 u38 38) u102 102),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u126 Z1546 126),Z7078,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2493,Z3661⟩,⟨⟨Z684,Z6068,Z684,Z684⟩,⟨(R Z1814 u67 67),(R Z7444 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2741,Z4922⟩,⟨⟨Z859,Z6368,Z859,Z859⟩,⟨(R (R Z2054 u38 38) u56 56),Z7701,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u121 Z2958 121),(R (R Z5227 u29 29) u93 93)⟩,⟨⟨(R u7 Z1148 7),Z6708,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2294 u76 76),(R Z3259 u128 128),(R (R Z5530 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21788 ok21788)
