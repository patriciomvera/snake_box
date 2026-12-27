import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2684551179) (lf 7969903248337021779988) (lf 90117)) (node (lf 2617548835) (lf 105557411659816) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1080990361923141690) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 1130507971886301232) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1269899) (lf 112159514787898) (lf 882793494874718240) (lf 1269899)) (node (lf 11476942986) (lf 1117024657037197352) (lf 11476942986) (lf 11476942986)) (node (lf 1744981) (lf 131956697071716) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 101165002031112) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 94561490010136) (lf 972870984980430890) (lf 12013723795)) (node (lf 101717107957927) (lf 112155286782004) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698504347) (lf 138001997414408) (lf 14698504347) (lf 14698504347)) (node (lf 3227927) (lf 882809985133166600) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 819740897712701468) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 864791191127326774) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 1130491477735243802) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260753) (lf 909828289194442764) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1138823) (lf 94567328481320) (lf 7231871356900223533078) (lf 1138823)) (node (lf 55528894308389) (lf 116553870164008) (lf 55528894308389) (lf 55528894308389)) (node (lf 1495237412451287052) (lf 139650862661696) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1657386792259289136) (lf 16443179112) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6346382602072256233604) (lf 1116998270033264704) (lf 828759099465662500) (lf 6346382602072256233604)) (node (lf 1062946280693907620) (lf 1144008871808237612) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 981896876067078220) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056413) (lf 82470351585288) (lf 2056413) (lf 2056413))) (node (node (lf 954848892909928580) (lf 119852807700504) (lf 130854232637544) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 1116998268757737524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255887) (lf 1130494775330652172) (lf 15101255887) (lf 15101255887)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 100066027552796) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 8855419040162426601526) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 1130494776672829472) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408225) (lf 675621314945531924) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409392645) (lf 139647305891880) (lf 909809593470238742) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 14630469672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 131955086458956) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 138001997496390) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 8781415882289246978086) (lf 1302673)) (node (lf 35737416605737) (lf 1080958476085575724) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577650887) (lf 1035947768177016922) (lf 16577650887) (lf 16577650887)) (node (lf 3219847) (lf 101166075904008) (lf 3219847) (lf 3219847))) (node (node (lf 963870385950048390) (lf 1117004865827602456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532525) (lf 1080976068271767604) (lf 532525) (lf 532525)) (node (lf 1144037465017401502) (lf 1130485979774369812) (lf 1144037465017401502) (lf 1144037465017401502)) (node (lf 3309873) (lf 6124994649384040972300) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 105563585773596) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 14630469690) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 1130500274499485732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506539) (lf 828750302298767380) (lf 3506539) (lf 3506539)))) (node (node (node (lf 581639) (lf 123154631229492) (lf 7305658335394219212826) (lf 581639)) (node (lf 26940786647049) (lf 119853881704488) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 136353804124246) (lf 5839167571) (lf 5839167571)) (node (lf 8523817079) (lf 738667307118723080) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 1144046256076603504) (lf 91266445082662) (lf 3288604689)) (node (lf 1466419) (lf 8265105209906579554348) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1144050653250650218) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 792726996127137800) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 774704900767809564) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 1117019159478976564) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 1130534358286712852) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 828750301761896460) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919820304) (lf 8486457122796149047324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127008023044291) (lf 116555346772026) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080994217999302828) (lf 1130514568285077542) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3424633) (lf 7010510426915794632724) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548871) (lf 1138712) (lf 6051252714582900473878) (lf 548871)) (node (lf 11476967587) (lf 7113965608) (lf 11476967587) (lf 11476967587)) (node (lf 981897982156300482) (lf 139646433312826) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 139654084813030) (lf 1130522265537675312) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 42334217805837) (lf 126452897726522) (lf 6272640672762163413028) (lf 42334217805837)) (node (lf 26941055131661) (lf 864785690750517292) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522515988) (lf 131956831289446) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1693419988264484952) (lf 81369229328392) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1220629) (lf 1144008871808172056) (lf 96764003221552) (lf 1220629)) (node (lf 101717107859607) (lf 125351036928052) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853205) (lf 16845176840) (lf 14832853205) (lf 14832853205)) (node (lf 3522841) (lf 972881979022753800) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 918820090991247388) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624206496) (lf 117659958689846) (lf 106115624206496) (lf 106115624206496)) (node (lf 9003074083391570215076) (lf 1130500273828397082) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424597) (lf 76972793921548) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 747680008495218710) (lf 1204363)) (node (lf 125905692565637) (lf 126450682773544) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 9371927879724791709760) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507124990128) (lf 1130512370872401982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980775231620) (lf 14228217940) (lf 7969786163542802956324) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 9150548947436481200212) (lf 48934106488855) (lf 48934106488855)) (node (lf 137455329968348) (lf 882790193923571720) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 47830836387863) (lf 963875879145439256) (lf 107759119499332) (lf 47830836387863)) (node (lf 12886417590) (lf 14630469684) (lf 12886417590) (lf 12886417590)) (node (lf 17114603679) (lf 138001058463756) (lf 17114603679) (lf 17114603679)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 990879889489084556) (lf 9371765730346996776988) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 1144014369366818870) (lf 1613893) (lf 1613893)) (node (lf 135805189808295) (lf 138001058627616) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375461) (lf 6125012668180596998164) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630683653) (lf 1026915282369413164) (lf 8781623039076013375510) (lf 4630683653)) (node (lf 127005875298467) (lf 868392) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 119860995244116) (lf 1695947) (lf 1695947)) (node (lf 2023635) (lf 1130522267282505802) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 7969786164642314584102) (lf 1302663)) (node (lf 91880723694654925561987088) (lf 9150449846254446313516) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287348821) (lf 9372026973210245202010) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326211) (lf 972867685371379720) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 1117009263874179096) (lf 13745439023113) (lf 13745439023113)) (node (lf 368669) (lf 1026937269984591924) (lf 368669) (lf 368669)) (node (lf 193520556769360) (lf 1130494775867523092) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506485) (lf 7453160222693544607756) (lf 3506485) (lf 3506485))) (node (node (lf 1302683) (lf 117658213859356) (lf 1302683) (lf 1302683)) (node (lf 1026937276495052932) (lf 868410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1130512369127571492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408241) (lf 7453205263087864905748) (lf 3408241) (lf 3408241)))) (node (node (node (lf 22541666164741) (lf 9329000500) (lf 972862188887408666) (lf 22541666164741)) (node (lf 10920940888539839889416) (lf 1117015860944044072) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5839151123) (lf 126458467762266) (lf 5839151123) (lf 5839151123)) (node (lf 8523800679) (lf 855760899175186440) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 10469212184) (lf 792726998274670634) (lf 11879456909)) (node (lf 12282388627) (lf 100059450884148) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 137998775795720) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3293453) (lf 891806189405683720) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 10469310492) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200551833759) (lf 12214288438) (lf 140200551833759) (lf 140200551833759)) (node (lf 1035953273856082082) (lf 1130494776001740822) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 7969714092754625363980) (lf 3260743) (lf 3260743))) (node (node (lf 123708011454623) (lf 94561490010152) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035945575395639430) (lf 1035947767908483130) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929871) (lf 1130534359494672422) (lf 62129856929871) (lf 62129856929871)) (node (lf 3187075) (lf 7231916391796985692180) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 7969714098252183502870) (lf 286739)) (node (lf 12013854883) (lf 100059450884136) (lf 12013854883) (lf 12013854883)) (node (lf 981896882577490058) (lf 117660629778496) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 139654017630414) (lf 138001461477438) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 95117487743109) (lf 9060565050) (lf 7305658340891777351716) (lf 95117487743109)) (node (lf 97318390292621) (lf 963864884029063212) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 16643981418) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905775325369) (lf 738672804676943880) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801187861) (lf 125351036878872) (lf 104465953521726) (lf 46732801187861)) (node (lf 105015642841239) (lf 136347495383092) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305037) (lf 1130485979237498892) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 107757508788232) (lf 3293467) (lf 3293467))) (node (node (lf 1946329101) (lf 1008892084880834588) (lf 1946329101) (lf 1946329101)) (node (lf 5033730115) (lf 126456051843126) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 1130511268944838682) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408215) (lf 5903633724897170210836) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1597587) (lf 1138728) (lf 909828289865531414) (lf 1597587)) (node (lf 125355399856260) (lf 139646432919592) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062962225558880396) (lf 1144019866924957760) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974931) (lf 138001460822078) (lf 974931) (lf 974931))) (node (node (lf 253963) (lf 15436177510) (lf 7969849213937586257956) (lf 253963)) (node (lf 3154468903) (lf 918828887084318764) (lf 3154468903) (lf 3154468903)) (node (lf 119311441748119) (lf 9150611997831264501844) (lf 119311441748119) (lf 119311441748119)) (node (lf 210015244697662) (lf 747685501624123400) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 84023517546404981246148614) (lf 14362001432) (lf 108858631127110) (lf 84023517546404981246148614)) (node (lf 4228341787) (lf 868404) (lf 4228341787) (lf 4228341787)) (node (lf 17114554575) (lf 1130512367516958732) (lf 17114554575) (lf 17114554575)) (node (lf 3195179) (lf 7231790286609372577804) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 954848888547131420) (lf 2214846491) (lf 2214846491)) (node (lf 11953868503918561476612) (lf 981890277923356730) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1108012517094375590) (lf 1130514567882424352) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506533) (lf 7305604288900155785236) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221601413) (lf 100064886702132) (lf 828750302701420570) (lf 13221601413)) (node (lf 126456052375686) (lf 112157300195368) (lf 126456052375686) (lf 126456052375686)) (node (lf 1958095) (lf 14227947604) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 16845176912) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 126453166194790) (lf 101166210678822) (lf 1187857)) (node (lf 106114751766673) (lf 126455380754476) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348761) (lf 9150621013826612281444) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 792724797103849480) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 1026943867054456856) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823350956091) (lf 1008923970718318644) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101304993) (lf 138001058529300) (lf 15101304993) (lf 15101304993)) (node (lf 3522871) (lf 6272586616372495335436) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 131951865233436) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 954875276826345530) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630363545429098538) (lf 137999715991588) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359091) (lf 6493992585651732906004) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740061023700435124228) (lf 100064886734902) (lf 6494001599448057430048) (lf 9740061023700435124228)) (node (lf 58827831894059) (lf 1144039658134208552) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 139652607492186) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 76971182751752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 3489988632) (lf 972878685991010346) (lf 1543675923)) (node (lf 1387137825643986964) (lf 981884780365135924) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 137999715434504) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 855780690384781320) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897410068490) (lf 1026906483658653724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287656606) (lf 1008906378532044854) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731139018789) (lf 138001058545686) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 738667311682322444) (lf 3195211) (lf 3195211))) (node (node (lf 123708011454609) (lf 11543085096) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829174317131) (lf 1026943867054456890) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826572574767) (lf 1130507971483648042) (lf 69826572574767) (lf 69826572574767)) (node (lf 3383707) (lf 101165002522644) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 1035913685531148316) (lf 6493992586751244533782) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1144014369366392872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 126456722931776) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 138002266783818) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293049477) (lf 136348770959418) (lf 6494019616045590200356) (lf 95118293049477)) (node (lf 130304007577765) (lf 1035922479140732972) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307415701) (lf 139654620758136) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905573990584) (lf 855766396733407240) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 85771907383428) (lf 12214255640) (lf 111063023091786) (lf 85771907383428)) (node (lf 135802505322647) (lf 954868679756480564) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832738461) (lf 1130491476795719692) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 6979977224) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 1080949679992504348) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 139650191573046) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 137999044902938) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440987) (lf 828744804740546580) (lf 3440987) (lf 3440987)))) (node (node (node (lf 872488965) (lf 126453166161960) (lf 7969849206241004863510) (lf 872488965)) (node (lf 56627600613411) (lf 1080969471201902632) (lf 56627600613411) (lf 56627600613411)) (node (lf 1695823) (lf 119860458373196) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 138001863278660) (lf 679987) (lf 679987))) (node (node (lf 647215) (lf 17046790270) (lf 972867686445547556) (lf 647215)) (node (lf 7449468967) (lf 1008900880973905964) (lf 7449468967) (lf 7449468967)) (node (lf 119311441649815) (lf 9371954913417183887446) (lf 119311441649815) (lf 119311441649815)) (node (lf 1148555360443678910) (lf 87967909806088) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 118209782145171) (lf 16107044888) (lf 972888577166475338) (lf 118209782145171)) (node (lf 483381) (lf 954875276826345524) (lf 483381) (lf 483381)) (node (lf 1144037465285902542) (lf 137998105182220) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 3178801) (lf 7969660049559096819724) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 1026906483658801180) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 1144019866924613690) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 137999447556128) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 6051252713483388846100) (lf 3309929) (lf 3309929)))) (node (node (node (lf 882795696851353733) (lf 1138740) (lf 7969714100451206758426) (lf 882795696851353733)) (node (lf 57727112241189) (lf 1008922871206674472) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553901350691461298487312) (lf 119861129461846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9224480056518695862450) (lf 138004682096744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 131950724382826) (lf 7453376409769309945894) (lf 5435957261)) (node (lf 105564995944592) (lf 139649520484396) (lf 105564995944592) (lf 105564995944592)) (node (lf 66526426865689) (lf 9150666050922397696102) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227913) (lf 909818389160312840) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233353) (lf 136347495776280) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705567) (lf 1117015860944044084) (lf 69823216705567) (lf 69823216705567)) (node (lf 6913040483) (lf 1130512368053829652) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 7453178237092054122508) (lf 3309887) (lf 3309887))) (node (node (lf 53328528777233) (lf 8486421093999130017820) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736550504854511622) (lf 1144026463994478650) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177901) (lf 138001058676774) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 7969732111551181389844) (lf 3506547) (lf 3506547)))) (node (node (node (lf 221195) (lf 1116992772475125814) (lf 101165807829024) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1144040757645852712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134419) (lf 131956428636256) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 738671705165299720) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 125351036780568) (lf 7969885246033140170794) (lf 10403094675)) (node (lf 65425170161703) (lf 100062672109620) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558295504352788506) (lf 16443179016) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195157) (lf 111063023042568) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 7527046286976412385308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592289) (lf 1144014369366425654) (lf 4362592289) (lf 4362592289)) (node (lf 1603338648727093284) (lf 137998776270870) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3490125) (lf 765688909446594572) (lf 3490125) (lf 3490125))) (node (node (lf 8265006124671624773776) (lf 94565113888808) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 58829979607107) (lf 125351439925306) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438291535) (lf 1130522265135022122) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506559) (lf 7453367392674450538516) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155653) (lf 9060122648) (lf 81370840432660) (lf 155653)) (node (lf 2885984291) (lf 426024) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1117019159478976570) (lf 113813212455107) (lf 113813212455107)) (node (lf 140203907735759) (lf 1130512369932877872) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1400971) (lf 117657073008698) (lf 909815092638990368) (lf 1400971)) (node (lf 1417261) (lf 1144046255204073512) (lf 1417261) (lf 1417261)) (node (lf 48933972369429) (lf 136354743648356) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 855765297221763080) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 11543085080) (lf 972878686393663536) (lf 14161207443)) (node (lf 101717107957911) (lf 116553870164020) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410684874907) (lf 138002265882632) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 891817184522125320) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 85765799706652) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 9371810780636921724982) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008066820260036) (lf 1130493676758532122) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3342673) (lf 101164465651724) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204359) (lf 3489988615) (lf 7305658333195195957270) (lf 1204359)) (node (lf 55528894341157) (lf 119852807700520) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920055308) (lf 8486484164185122619456) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192107185) (lf 16845832296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 7010555471708161441828) (lf 7526974222789667537028)) (node (lf 1062946280693907596) (lf 819749694074175532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 8855419052257054507084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 720660604922314760) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747780) (lf 123151745237016) (lf 104460584615998) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 13690830900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603735) (lf 1130496974353940492) (lf 17114603735) (lf 17114603735)) (node (lf 3211559) (lf 5903624713299868942348) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 7822239228152575868956) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 9371927874227233570870) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1130496975696117792) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440993) (lf 8781325800401094754324) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483134469) (lf 94567328546860) (lf 7969903249436533407766) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 15033172008) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 136353133035596) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 138001997692998) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 1117010364661170262) (lf 828759099599880230) (lf 1695889)) (node (lf 62125695672361) (lf 1144008871808286764) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430036119) (lf 8855473103149164445786) (lf 14430036119) (lf 14430036119)) (node (lf 3227907) (lf 855774093314916360) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419851398) (lf 1026937269984591896) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 532509) (lf 1144026463994478644) (lf 532509) (lf 532509)) (node (lf 1144034166482518174) (lf 1130488178797658132) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3326257) (lf 6272568601973985820684) (lf 3326257) (lf 3326257))) (node (node (lf 1319071) (lf 9150449837458353291292) (lf 1319071) (lf 1319071)) (node (lf 1026937276964839618) (lf 15033172026) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66528037642341) (lf 134702523777060) (lf 66528037642341) (lf 66528037642341)) (node (lf 3285391) (lf 7010483405318030360596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1237127) (lf 125353654517812) (lf 101165405175834) (lf 1237127)) (node (lf 57727649128485) (lf 1080983764853276712) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 139652339056726) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 747674506507681800) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 1144050654123114616) (lf 972868785957175334) (lf 5436088337)) (node (lf 3691421747) (lf 8486466138791496826924) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 9372063014101892137072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195149) (lf 101166478606344) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 85765396955164) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691372703) (lf 139646433312820) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1130488178931875862) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7010483400919983849484) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919787536) (lf 9150539909450900865052) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023109831) (lf 1080980466318344250) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 137999850012710) (lf 1957999) (lf 1957999)) (node (lf 3449251) (lf 7969741118750436147220) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 116557561364504) (lf 6125039690877872898070) (lf 155659)) (node (lf 12013838499) (lf 131948911951912) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1144046255204073530) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131957436235982) (lf 138000521297968) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 80999653353768227677749252) (lf 126450682773515) (lf 6494001601647080685604) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 11543150636) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531270608053633044) (lf 136354877866086) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161192) (lf 972858889278226440) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29139004497941) (lf 100059182432280) (lf 972874283515314224) (lf 29139004497941)) (node (lf 135802102669479) (lf 126450682773556) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853197) (lf 138004682096648) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 104460584468488) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 954848888547082268) (lf 1946378261) (lf 1946378261)) (node (lf 106115221553312) (lf 119858981978166) (lf 106115221553312) (lf 106115221553312)) (node (lf 1099008066820014244) (lf 134702523695130) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490133) (lf 972854492306014220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335435) (lf 100064886702120) (lf 6494019608349008805910) (lf 1335435)) (node (lf 94569074278532) (lf 7114014760) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886822541) (lf 1035933474525855808) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175186096) (lf 1130514569895690302) (lf 16175186096) (lf 16175186096))) (node (node (lf 253969) (lf 14362402902) (lf 792723701350400036) (lf 253969)) (node (lf 3288719399) (lf 9371765739143089799212) (lf 3288719399) (lf 3288719399)) (node (lf 12618104419557713788950) (lf 8412724220483030745172) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089087) (lf 891797393312530440) (lf 2089087) (lf 2089087))) (node (node (lf 47832447000599) (lf 105560230330392) (lf 972885278631592004) (lf 47832447000599)) (node (lf 16644513974) (lf 15033172020) (lf 16644513974) (lf 16644513974)) (node (lf 14698602703) (lf 1130507969470382092) (lf 14698602703) (lf 14698602703)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 990878240020267148) (lf 864776894657544220) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505150531) (lf 9372026953419035902006) (lf 55530505150531) (lf 55530505150531)) (node (lf 1108016365720846534) (lf 1130507970812559392) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391845) (lf 6272586620770541846548) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630814725) (lf 94567328989228) (lf 6051252716781923729434) (lf 4630814725)) (node (lf 100066766635142) (lf 16107044904) (lf 100066766635142) (lf 100066766635142)) (node (lf 16040714443) (lf 123159530176596) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 138002266128458) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 125353654567012) (lf 792724800862027814) (lf 1695879)) (node (lf 91882494582086001678942224) (lf 116559775957036) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 9150612004428334268512) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 90166933094408) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 117654858416152) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 1035944469373550644) (lf 1564735) (lf 1564735)) (node (lf 193520556769312) (lf 1130496974890811412) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522869) (lf 675616915288408076) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 119857237147676) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 16107044922) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040680) (lf 1130514568150859812) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3441009) (lf 7969714097152671875092) (lf 3441009) (lf 3441009)))) (node (node (node (lf 22541666230281) (lf 131950724382772) (lf 6125057710773940551712) (lf 22541666230281)) (node (lf 1400875) (lf 1035953265466703912) (lf 1400875) (lf 1400875)) (node (lf 6107586579) (lf 14630600794) (lf 6107586579) (lf 6107586579)) (node (lf 8523800663) (lf 882782497342062600) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 1026906483658555416) (lf 7969786166841337839658) (lf 11879587985)) (node (lf 100067571941522) (lf 12214255668) (lf 100067571941522) (lf 100067571941522)) (node (lf 136354006221012) (lf 137999044263944) (lf 136354006221012) (lf 136354006221012)) (node (lf 3326221) (lf 909820588183601160) (lf 3326221) (lf 3326221))) (node (node (lf 85231410240267290920763402) (lf 918820090991149084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 918834384642457654) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876069) (lf 1130496975025029142) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 720652913172807692) (lf 3293511) (lf 3293511))) (node (node (lf 106113677893777) (lf 819749693805658152) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035945575865442438) (lf 119853881704506) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 62129856929839) (lf 1130500274902138922) (lf 62129856929839) (lf 62129856929839)) (node (lf 3219847) (lf 7969786154746709934100) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548883) (lf 85771235573788) (lf 720658410730946582) (lf 548883)) (node (lf 15235080355) (lf 864791188308672552) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 119859653066816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 134703329247300) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 9329000506) (lf 7969741127546529169444) (lf 95118293082253)) (node (lf 95119232770189) (lf 981879282806980652) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 17046683754) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905708437720) (lf 747680004065902600) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 83417800140907063963435012) (lf 126450682724376) (lf 1071961177267748926) (lf 83417800140907063963435012)) (node (lf 100617327796375) (lf 139646432919604) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 1103466580496564236) (lf 15101304989) (lf 15101304989)) (node (lf 3178785) (lf 909835981346619400) (lf 3178785) (lf 3178785))) (node (node (lf 88521223397525) (lf 1026906483658752028) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033746499) (lf 12214681654) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616103) (lf 1130512368456482842) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424599) (lf 6124994653782087483412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 125353654517800) (lf 972878684648833046) (lf 1597603)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 9372026958916594040896) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 253959) (lf 16107266160) (lf 7969876235535350530084) (lf 253959)) (node (lf 4228243499) (lf 954857684640153644) (lf 4228243499) (lf 4228243499)) (node (lf 14564384967) (lf 9372026969911710318676) (lf 14564384967) (lf 14564384967)) (node (lf 17114783983) (lf 792721498568917000) (lf 17114783983) (lf 17114783983))) (node (node (lf 84023517546408279848181766) (lf 15033171992) (lf 972886378143219782) (lf 84023517546408279848181766)) (node (lf 3959775259) (lf 16107044916) (lf 3959775259) (lf 3959775259)) (node (lf 17114554527) (lf 1103492968776024076) (lf 17114554527) (lf 17114554527)) (node (lf 3244331) (lf 7305577262904345001996) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 963856087936090140) (lf 2214846487) (lf 2214846487)) (node (lf 11953940561512599404548) (lf 1035933474257109050) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720617126) (lf 134700912476192) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359079) (lf 7453178241490100633620) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 9328607284) (lf 7010483408616565243930) (lf 11074183301)) (node (lf 1035927981061849222) (lf 1080976068271767592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 131955623329876) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 138004682096720) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 1080990363735162982) (lf 7969849215037097885734) (lf 1140957193)) (node (lf 132504104607917) (lf 11543593004) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882073) (lf 9150666049822886068324) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 101166210138120) (lf 3383707) (lf 3383707))) (node (node (lf 18143619751945) (lf 123152416636952) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823350956087) (lf 1080983764853276724) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272225) (lf 1130507970007253012) (lf 15101272225) (lf 15101272225)) (node (lf 3211583) (lf 828747003226963980) (lf 3211583) (lf 3211583))) (node (node (lf 53328528793629) (lf 136349911810076) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027664488512300269574) (lf 1026932871938015290) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1630361895557480490) (lf 1130534359360454692) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 7231862348601457147924) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740061028098951421958) (lf 1035927979182309430) (lf 7969741125347505913888) (lf 9740061028098951421958)) (node (lf 90067113590792198824411146) (lf 126450951569448) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 125359358771296) (lf 14295916691) (lf 14295916691)) (node (lf 17114800375) (lf 675621309442588680) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 3892641816) (lf 101166479114282) (lf 1812111379)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 190221619183690) (lf 137999849668616) (lf 190221619183690) (lf 190221619183690)) (node (lf 3260687) (lf 891809487940616200) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 774704901304713244) (lf 120407194837147) (lf 120407194837147)) (node (lf 139650796011678) (lf 1035927976698921014) (lf 139650796011678) (lf 139650796011678)) (node (lf 1603338648727339076) (lf 1130507970141470742) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244363) (lf 7305658327697637818380) (lf 3244363) (lf 3244363))) (node (node (lf 864779649745649808) (lf 963864884028997672) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 50032947060803) (lf 123152416636986) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 1130512369530224682) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 972878684514615316) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 1116978478823964700) (lf 7969732112650693017622) (lf 1204357)) (node (lf 1351717) (lf 105557411708968) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 12885770304) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 16443179088) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479093893) (lf 139647305891898) (lf 7010528450110397169700) (lf 112710479093893)) (node (lf 130304007577741) (lf 94565113954348) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330671253) (lf 8855392030659290234956) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089211) (lf 891795194289242120) (lf 2089211) (lf 2089211))) (node (node (lf 954848892909928580) (lf 954863182198259736) (lf 111063023288394) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 981890277923356724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8265136760400524181660) (lf 1103472078054785036) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3293473) (lf 118754235842568) (lf 3293473) (lf 3293473))) (node (node (lf 121506572230797) (lf 1116978477548339228) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235326147) (lf 9371864823832450269238) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 1130534358689366042) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473755) (lf 7010438369321756573716) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1409359877) (lf 9329000488) (lf 7453367393773962166294) (lf 1409359877)) (node (lf 56628540153895) (lf 1144019866924613672) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 123158993305676) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 1103500669115629636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 981896878281670732) (lf 1071946878650482724) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 14430134471) (lf 8486511200076538052698) (lf 14430134471) (lf 14430134471)) (node (lf 3162371) (lf 747687700647411720) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 16643981336) (lf 118754235842640) (lf 118209782210711)) (node (lf 483373) (lf 963882476215304244) (lf 483373) (lf 483373)) (node (lf 1008926177661403294) (lf 134699570495500) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3211569) (lf 666609717644263436) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 85769020981276) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 13690830906) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 1130534359092019232) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391851) (lf 6125039689778361270292) (lf 3391851) (lf 3391851)))) (node (node (node (lf 73735) (lf 112159514787892) (lf 6272631660065350516762) (lf 73735)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473473078771728) (lf 123159664394326) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2040053) (lf 666609712007053320) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 136348770959466) (lf 891803991053746214) (lf 2214731785)) (node (lf 131953275011216) (lf 7896161321232462676012) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769369) (lf 9372026979807314968678) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 972868784883023880) (lf 3260681) (lf 3260681))) (node (node (lf 10330573015638421438472) (lf 139646433312792) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 96111964126363120197550110) (lf 1117018059967332404) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181475939) (lf 1130514567077117972) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 7969687071156861091852) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 918820093004709916) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821735768159698950) (lf 963886874261880890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 1130507971215212582) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 738671709728833556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 352267) (lf 105562444922938) (lf 972878685319921696) (lf 352267)) (node (lf 94569476931722) (lf 131948912394280) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698569923) (lf 136354475212896) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 747678904554258440) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 7113867288) (lf 8781541985277836836906) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1080963973643681844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853147) (lf 16845832200) (lf 14832853147) (lf 14832853147)) (node (lf 3227925) (lf 118759604551688) (lf 3227925) (lf 3227925))) (node (node (lf 981871590655615114) (lf 7822194192156302082076) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356162593) (lf 105565330604086) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 1130522263792844822) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178833) (lf 7969786150348663422988) (lf 3178833) (lf 3178833))) (node (node (lf 1008911880453079184) (lf 1144008871808172072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 99739700883462732043010058) (lf 1080989262411497530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 138000118644778) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539327) (lf 882786896194338836) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286725) (lf 9328558104) (lf 972858890352525332) (lf 286725)) (node (lf 2886000675) (lf 112155286732840) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 1144040757645852730) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452495) (lf 1130514568956166192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1663115) (lf 119856096297018) (lf 87967910199328) (lf 1663115)) (node (lf 26941055131685) (lf 819749693805723692) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 139653278580836) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 891794094777597960) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 954857684640038936) (lf 101166881767472) (lf 14161240211)) (node (lf 105015777091751) (lf 117653516009524) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224362949183415074970) (lf 16844980232) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 909831583300042760) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 864776894657495068) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 112162400469046) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099008066820260004) (lf 1130494776270176282) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375445) (lf 972878683977744396) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335431) (lf 3489988619) (lf 747680006884605974) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 123151745237032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886871749) (lf 981890278997311552) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175186156) (lf 138004682702958) (lf 16175186156) (lf 16175186156))) (node (node (lf 7527046280383705464964) (lf 14227767303) (lf 7305703376888051138596) (lf 7527046280383705464964)) (node (lf 1062944631225090188) (lf 100067101294636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 9371927886321861476428) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 738675003700232200) (lf 2007261) (lf 2007261))) (node (node (lf 1237015) (lf 7114014744) (lf 972881980096708670) (lf 1237015)) (node (lf 9076653868811560468630) (lf 14227767348) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101255839) (lf 1130500272888872972) (lf 15101255839) (lf 15101255839)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 8043600157037493141532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 8855473083357955145782) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941351) (lf 1130500274231050272) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490145) (lf 5903651739295679725588) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630618117) (lf 94567328596012) (lf 82470352060438) (lf 4630618117)) (node (lf 88859811120685952419553286) (lf 15301640232) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 139651667968076) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 1130534361642156102) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 119856096428122) (lf 7010555472807673069606) (lf 1302667)) (node (lf 62126769446957) (lf 105564659515436) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076770979996205891734) (lf 9371981937213971415130) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3252619) (lf 891802890870751240) (lf 3252619) (lf 3252619))) (node (node (lf 7896026205551422750854) (lf 1035944469373550616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 434221) (lf 963886874261880884) (lf 434221) (lf 434221)) (node (lf 1843297) (lf 1130491477332590612) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 6493929530858903093260) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 112160655638556) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 15301640250) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454227497) (lf 138001058660388) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309935) (lf 7231844334202947633172) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1368199) (lf 126450682724363) (lf 972878684917268506) (lf 1368199)) (node (lf 57727112224777) (lf 1117012562409111592) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704933395) (lf 123159932829786) (lf 5704933395) (lf 5704933395)) (node (lf 8121147479) (lf 765688905285599240) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 774704900767711256) (lf 1071947978162110502) (lf 5436219409)) (node (lf 3959873587) (lf 9371909854331165917228) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570708) (lf 137998104625160) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244301) (lf 855777391849848840) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 85765799608348) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117047) (lf 1144046255204073524) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 1130491477466808342) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 7305631306099873546252) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 9150566931048665137180) (lf 106113677910173) (lf 106113677910173)) (node (lf 963883583311200390) (lf 1144030862041055290) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929895) (lf 1130522264866586662) (lf 62129856929895) (lf 62129856929895)) (node (lf 3473785) (lf 747678908983590932) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 126453166161944) (lf 6493974572352735019030) (lf 286731)) (node (lf 15235063971) (lf 136347495333928) (lf 15235063971) (lf 15235063971)) (node (lf 927853687049044106) (lf 112163071557696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 139654084813006) (lf 1130534360165761072) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 81000833945388945089052676) (lf 126453166161978) (lf 828753601907441700) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 918828887084269612) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522401300) (lf 139653412798566) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 206716307161176) (lf 81370839941128) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 46731190542357) (lf 426008) (lf 909831590682116158) (lf 46731190542357)) (node (lf 135802102669463) (lf 7114014772) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832853149) (lf 1103463281961631756) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 1071961172301299720) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 963856087936040988) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 123157516910646) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138001058578458) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 1071933684510949388) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 9328607272) (lf 7969759134248457289750) (lf 1597579)) (node (lf 125355869642914) (lf 131948912001064) (lf 125355869642914) (lf 125355869642914)) (node (lf 1062970472097464516) (lf 8855473088855513284672) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175169712) (lf 138001460625470) (lf 16175169712) (lf 16175169712))) (node (node (lf 385041) (lf 14630871130) (lf 972878685588357156) (lf 385041)) (node (lf 4228259887) (lf 864785690750566444) (lf 4228259887) (lf 4228259887)) (node (lf 14564384979) (lf 8855446078252865290324) (lf 14564384979) (lf 14564384979)) (node (lf 210015244697710) (lf 909811792090447880) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 84022336846697872777953286) (lf 13690830872) (lf 1071964470836527172) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 15301640244) (lf 16644571321) (lf 16644571321)) (node (lf 17114554583) (lf 1103489670241091596) (lf 17114554583) (lf 17114554583)) (node (lf 3457321) (lf 828743704692031500) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489035404) (lf 10469457948) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042086981) (lf 12885426234) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720846502) (lf 1103489671583268896) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424613) (lf 828747003763834900) (lf 3424613) (lf 3424613)))) (node (node (node (lf 10000375941) (lf 1080958477897957420) (lf 6125039693076896153626) (lf 10000375941)) (node (lf 126455045701766) (lf 16643981352) (lf 126455045701766) (lf 126455045701766)) (node (lf 1695943) (lf 125358553464916) (lf 1695943) (lf 1695943)) (node (lf 2056419) (lf 1130534361910591562) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1117018061242564708) (lf 909828290939273254) (lf 1695903)) (node (lf 91882494649641645491191824) (lf 119858310889516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48934106603545) (lf 1080987063388291168) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 1071946878649925640) (lf 3449251) (lf 3449251))) (node (node (lf 18143619768329) (lf 1144031961552699416) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244535) (lf 1080980466318344244) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 1130500273425743892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3359031) (lf 6051225687487578062860) (lf 3359031) (lf 3359031))) (node (node (lf 1302679) (lf 123155772080156) (lf 1302679) (lf 1302679)) (node (lf 1026937276964839556) (lf 16643981370) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 134701180911652) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457393) (lf 720657311219318804) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79790579942186610048679940) (lf 136348502523956) (lf 7969732118148251156512) (lf 79790579942186610048679940)) (node (lf 58827026571307) (lf 1080989262411497512) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 131956025983066) (lf 14430150867) (lf 14430150867)) (node (lf 8523800631) (lf 891789696731021320) (lf 8523800631) (lf 8523800631))) (node (node (lf 96767761850508) (lf 1035913683047514136) (lf 792726999885283370) (lf 96767761850508)) (node (lf 3557187605) (lf 918834384642424884) (lf 3557187605) (lf 3557187605)) (node (lf 136354476007638) (lf 134700912082952) (lf 136354476007638) (lf 136354476007638)) (node (lf 3162383) (lf 972870983906312200) (lf 3162383) (lf 3162383))) (node (node (lf 85232590831888008332066826) (lf 954848888546983964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139650863194294) (lf 954863182198292534) (lf 139650863194294) (lf 139650863194294)) (node (lf 57731139264581) (lf 1130500273559961622) (lf 57731139264581) (lf 57731139264581)) (node (lf 3342663) (lf 6493992581253686394892) (lf 3342663) (lf 3342663))) (node (node (lf 123705863938193) (lf 94561892663336) (lf 123705863938193) (lf 123705863938193)) (node (lf 8486466157489704943750) (lf 1080983764853276730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574823) (lf 134702523826218) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 792714905257377812) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 6125057705276382412822) (lf 548899)) (node (lf 12013887651) (lf 12214255656) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 123158187999296) (lf 1679437) (lf 1679437)) (node (lf 62129856913489) (lf 134703463465030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479126669) (lf 131950724382778) (lf 747687705076613156) (lf 112710479126669)) (node (lf 130303739125925) (lf 1008900880973856812) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510599237829) (lf 136355548954736) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905708437688) (lf 792716001010696200) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117108525670547) (lf 7113965592) (lf 909834889216999492) (lf 117108525670547)) (node (lf 105015642742935) (lf 12885426228) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130488178260787212) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 1071965570347876360) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397517) (lf 1035913683047710748) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 131953610063926) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 1130514567479771162) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359067) (lf 6272568606372032331796) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726504) (lf 101165136936982) (lf 7158066364012550996100)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 1130512371275055172) (lf 811091) (lf 811091))) (node (node (lf 385055) (lf 16644137080) (lf 909817291662245924) (lf 385055)) (node (lf 7449468971) (lf 963864884029112364) (lf 7449468971) (lf 7449468971)) (node (lf 14564384919) (lf 1008923971389489238) (lf 14564384919) (lf 14564384919)) (node (lf 17114783935) (lf 101165807435784) (lf 17114783935) (lf 17114783935))) (node (node (lf 84023517546408279781031942) (lf 15301640216) (lf 1071965570348154950) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 16643981364) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114521807) (lf 1130514566540247052) (lf 17114521807) (lf 17114521807)) (node (lf 3260715) (lf 7453151215494289850380) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 981870486714007580) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 105560230330426) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 137999447359520) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424615) (lf 693635711844433940) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 105562444922932) (lf 7305631313796454940698) (lf 13221666949)) (node (lf 26940786663461) (lf 1117004865827602472) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396644407632502292496) (lf 136353669906516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859763) (lf 138003205652568) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 1117019160754192486) (lf 855775195645329446) (lf 2214731789)) (node (lf 132503030833297) (lf 131952938975276) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 1080990361923174502) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 855775192826560520) (lf 3178761) (lf 3178761))) (node (node (lf 48930482233365) (lf 1144037459110920216) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638576148527) (lf 1117012562409111604) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 1103489670777962516) (lf 123709823844512) (lf 123709823844512)) (node (lf 3244351) (lf 7010456379322219577356) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732825) (lf 139648446742556) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1035940071326974010) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 1130496976098770982) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 7305649324896429572116) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1138699) (lf 100064887128118) (lf 747685506053357600) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1080990361923141672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698602707) (lf 126458870415456) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 693635708220506120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 105557411561496) (lf 7453367404769078444074) (lf 1812127763)) (node (lf 34638307680295) (lf 1026920777309929524) (lf 34638307680295) (lf 34638307680295)) (node (lf 190221619183642) (lf 138000118136840) (lf 190221619183642) (lf 190221619183642)) (node (lf 3293455) (lf 972874282441244680) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 774704901707366428) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 100062672142390) (lf 1581121) (lf 1581121)) (node (lf 1603338648727339044) (lf 1130512368188047382) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3293515) (lf 7453250294686092181516) (lf 3293515) (lf 3293515))) (node (node (lf 1008894837821505680) (lf 981879282806915112) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 1080987063388209210) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030076833871) (lf 1130514568553513002) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441023) (lf 101165002719252) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 94560953106439) (lf 738672809240461334) (lf 1335429)) (node (lf 29140078370853) (lf 475176) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 131954281152576) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138960) (lf 16845832272) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112711552835717) (lf 1026926277485690944) (lf 7969759141945038684196) (lf 112711552835717)) (node (lf 130303739076749) (lf 1080958476085526572) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 8043744298613848326220) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056411) (lf 909809593067159560) (lf 2056411) (lf 2056411))) (node (node (lf 116558702747794) (lf 475160) (lf 12348883024) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 105560230330420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101288663) (lf 1130493675819008012) (lf 15101288663) (lf 15101288663)) (node (lf 3178789) (lf 130849266532360) (lf 3178789) (lf 3178789))) (node (node (lf 88521223348365) (lf 819740897981153308) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8855392018564662329398) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1103472079396962336) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490139) (lf 7453160227091591118868) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483101701) (lf 131950724382760) (lf 882787995705966614) (lf 2483101701)) (node (lf 56628540203047) (lf 13690830888) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 126457528238156) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1130534361507938372) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 7231889380094826070054) (lf 1187979)) (node (lf 1450033) (lf 1035922479140782124) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1008926170412744794) (lf 14430134423) (lf 14430134423)) (node (lf 3187075) (lf 765702099425329160) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 17046683672) (lf 130849266532432) (lf 819742003734659206)) (node (lf 483357) (lf 1008918473160097844) (lf 483357) (lf 483357)) (node (lf 1144037465285902494) (lf 1103512759985618956) (lf 1144037465285902494) (lf 1144037465285902494)) (node (lf 3244337) (lf 8781316788803793485836) (lf 3244337) (lf 3244337))) (node (node (lf 10805829787) (lf 1080949679992553500) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 14227767354) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 1130494776941264932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3441003) (lf 6272613642368306118676) (lf 3441003) (lf 3441003)))) (node (node (node (lf 188423) (lf 116557561364532) (lf 6493992588950267789338) (lf 188423)) (node (lf 57727649128487) (lf 1008923970718318632) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396716473473078755344) (lf 14362165334) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2007269) (lf 693631310173929480) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 139647305891946) (lf 8781541983078813581350) (lf 3288473609)) (node (lf 1080969475564863632) (lf 8265096202707324796972) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123709622509781) (lf 9372063008604333998182) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 91266444738568) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1117024657037197336) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608856825886) (lf 1144039658134208564) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181492323) (lf 134700107169812) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 6051252709085342334988) (lf 3547567) (lf 3547567))) (node (node (lf 87045020344130017658339344) (lf 9150503880653881835548) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 118211393151171) (lf 1008922871206674490) (lf 118211393151171) (lf 118211393151171)) (node (lf 15906676909) (lf 1130511269750145062) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 6272640663966070390804) (lf 3375481) (lf 3375481)))) (node (node (node (lf 614411) (lf 1105978) (lf 101165808025632) (lf 614411)) (node (lf 11544125578) (lf 136347495776296) (lf 11544125578) (lf 11544125578)) (node (lf 14698569875) (lf 126459138850916) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 765693303332175880) (lf 17114783959) (lf 17114783959))) (node (node (lf 14161191059) (lf 136347495235608) (lf 972870983906623530) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 105557411708980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698569931) (lf 138001460477960) (lf 14698569931) (lf 14698569931)) (node (lf 3162391) (lf 12348882952) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 8412490002516081475612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691389105) (lf 7527136373262611120182) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681061) (lf 137998776467478) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211601) (lf 792710507210866700) (lf 3211601) (lf 3211601))) (node (node (lf 1008911880453062800) (lf 100059182432296) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291179273090748661770) (lf 1144039658134208570) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332567638062) (lf 1130534359763107882) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 85771235328024) (lf 882786897804951572) (lf 85771235328024) (lf 85771235328024)))))) (node (node (node (node (node (lf 548869) (lf 9060171800) (lf 8781623037976501747732) (lf 548869)) (node (lf 11208532131) (lf 123151745187880) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 131948912394298) (lf 120410416439491) (lf 120410416439491)) (node (lf 1144046262788341966) (lf 138000521101360) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1155085) (lf 125353654517818) (lf 972865487422292000) (lf 1155085)) (node (lf 3288703019) (lf 94561892728876) (lf 3288703019) (lf 3288703019)) (node (lf 1531272257522516036) (lf 15435907174) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2039929) (lf 909808493555515400) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1026915279751708696) (lf 855780693203468336) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 123151745237044) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305051) (lf 138003205521416) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 104458973855752) (lf 3326231) (lf 3326231))) (node (node (lf 2214830107) (lf 10469408796) (lf 2214830107) (lf 2214830107)) (node (lf 106115624272032) (lf 116560447045686) (lf 106115624272032) (lf 106115624272032)) (node (lf 1099004218327990436) (lf 1130496975293464602) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 101164465848332) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597575) (lf 9328558120) (lf 7969741119849947774998) (lf 1597575)) (node (lf 125905692565667) (lf 125351036928040) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 8855419045659984740416) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990128) (lf 1130511271360757822) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7527046286980976582794) (lf 14227767307) (lf 7453277329477995986980) (lf 7527046286980976582794)) (node (lf 1062946280693858444) (lf 7822239236948668891180) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 8855401042256591503444) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 747682203089190920) (lf 1941725) (lf 1941725))) (node (node (lf 30238650343447) (lf 139646432919576) (lf 972885277557784644) (lf 30238650343447)) (node (lf 136902151184567) (lf 14362001460) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603727) (lf 134702523580428) (lf 17114603727) (lf 17114603727)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489084564) (lf 819740901202378780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 9371981917422762115126) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143297191) (lf 134702523744288) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 6051225691885624573972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 864785695783780396) (lf 972859989864153110) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 15435874344) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 117661971955796) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 138002265931850) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 1080983766665396314) (lf 7305703377987562766374) (lf 1695883)) (node (lf 62126769446953) (lf 7822284272944942678060) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777753) (lf 1080983764853407834) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 909817289648668680) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1080980466318344216) (lf 18143619768341) (lf 18143619768341)) (node (lf 434205) (lf 1008922871206674484) (lf 434205) (lf 434205)) (node (lf 53332287299617) (lf 1130493676355878932) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 7231799293808627335180) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 15435874362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 1130507971080994852) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375473) (lf 7305631310497920057364) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1630343) (lf 126453166161972) (lf 101165405372442) (lf 1630343)) (node (lf 57727649128457) (lf 1144034160575987752) (lf 57727649128457) (lf 57727649128457)) (node (lf 6107619411) (lf 125358956118106) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 792710503452475400) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715085) (lf 819740897712504856) (lf 7453277332776530870314) (lf 10805715085)) (node (lf 12282388643) (lf 9371972904725949218860) (lf 12282388643) (lf 12282388643)) (node (lf 123159866687700) (lf 137998641561608) (lf 123159866687700) (lf 123159866687700)) (node (lf 3260685) (lf 882798990016725000) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 864776894657396764) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117023) (lf 864791188308705334) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504007331) (lf 1130493676490096662) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 7453205258689818394636) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 1116978477548781596) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 1144031961552699450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574827) (lf 137999850209318) (lf 69826572574827) (lf 69826572574827)) (node (lf 3506553) (lf 7969759133148945661972) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548875) (lf 85771235524636) (lf 828750302432985110) (lf 548875)) (node (lf 11476983971) (lf 139646432870440) (lf 11476983971) (lf 11476983971)) (node (lf 981897982156300426) (lf 116561118134336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1144046262788341966) (lf 134702926594110) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 81000834017446539126980612) (lf 7114014727) (lf 7010510435711887654948) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 954857684640104492) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 16107044970) (lf 119311307530437) (lf 119311307530437)) (node (lf 206716307046488) (lf 720658405899026440) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 46732801155093) (lf 123151745187864) (lf 972881985465417790) (lf 46732801155093)) (node (lf 105015642841255) (lf 131948912001076) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305045) (lf 1130484879725854732) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 909834881834975240) (lf 3277083) (lf 3277083))) (node (node (lf 2214830101) (lf 981870486713958428) (lf 2214830101) (lf 2214830101)) (node (lf 4765294659) (lf 125356540198966) (lf 4765294659) (lf 4765294659)) (node (lf 65428391796839) (lf 1130507970409906202) (lf 65428391796839) (lf 65428391796839)) (node (lf 3359063) (lf 5682272796012252938260) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335443) (lf 105562444922920) (lf 7969786155846221561878) (lf 1335443)) (node (lf 1026915284114751620) (lf 136347495383080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 990904631520952460) (lf 1080969471202246720) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974947) (lf 1130522266477199422) (lf 974947) (lf 974947))) (node (node (lf 647185) (lf 15033524320) (lf 101166076461092) (lf 647185)) (node (lf 7449485359) (lf 11543199788) (lf 7449485359) (lf 7449485359)) (node (lf 119311441748167) (lf 9150593983432754987092) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 738678302235164680) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 84023517438318590189256710) (lf 14227767320) (lf 8781560015069509140550) (lf 84023517438318590189256710)) (node (lf 4228341803) (lf 15435874356) (lf 4228341803) (lf 4228341803)) (node (lf 14698602655) (lf 1130511268005314572) (lf 14698602655) (lf 14698602655)) (node (lf 3162411) (lf 7010429357724455305228) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 918820090991296540) (lf 1302559) (lf 1302559)) (node (lf 55530505150469) (lf 954868679756480570) (lf 55530505150469) (lf 55530505150469)) (node (lf 1071983720075411622) (lf 1130512368859136032) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457381) (lf 7010456383720266088468) (lf 3457381) (lf 3457381)))) (node (node (node (lf 11074117765) (lf 1116987274916986924) (lf 6272613645666841002010) (lf 11074117765)) (node (lf 1035927981061849222) (lf 17046683688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 126458065109076) (lf 16040714439) (lf 16040714439)) (node (lf 2056403) (lf 138003205521488) (lf 2056403) (lf 2056403))) (node (node (lf 927828394321723526) (lf 1144039659006836836) (lf 972878685722574886) (lf 927828394321723526)) (node (lf 91882494649641645491159056) (lf 125355869110316) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769431) (lf 8855473108646722584676) (lf 66526963769431) (lf 66526963769431)) (node (lf 3482023) (lf 765703198936973320) (lf 3482023) (lf 3482023))) (node (node (lf 48930482233367) (lf 1117012562409111576) (lf 48930482233367) (lf 48930482233367)) (node (lf 35738356244527) (lf 1117009263874179124) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305049) (lf 134702523645972) (lf 15101305049) (lf 15101305049)) (node (lf 3424567) (lf 6125012663782550487052) (lf 3424567) (lf 3424567))) (node (node (lf 1564831) (lf 126454307012636) (lf 1564831) (lf 1564831)) (node (lf 1630279) (lf 17046683706) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098570) (lf 137999715794980) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 136348770959412) (lf 738678306798600224) (lf 9739988966106397196292)) (node (lf 58827831877675) (lf 1117018059967332392) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 136354072559706) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 909804095508938760) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 94560953106456) (lf 855785095679164458) (lf 1204243)) (node (lf 3557072917) (lf 954863182198259764) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007636) (lf 137999446966280) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 101166881308680) (lf 3211535) (lf 3211535))) (node (node (lf 85232590957989897477251082) (lf 1008892084880736284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139650863194270) (lf 981884780365168694) (lf 139650863194270) (lf 139650863194270)) (node (lf 55531981545509) (lf 134702523662358) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 7969732107153134878732) (lf 3162443) (lf 3162443))) (node (node (lf 123708011454621) (lf 864785690750451752) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 1144034160575987770) (lf 1663051) (lf 1663051)) (node (lf 69826572574799) (lf 138001058709546) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359103) (lf 855785094202769428) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954848892238331932) (lf 6272631657866327261206) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1026920777309929512) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 125357211287616) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913457) (lf 138001998348358) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112711552868493) (lf 136348502523962) (lf 8781397866791225835556) (lf 112711552868493)) (node (lf 97318390243469) (lf 1026915279751774252) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510599237781) (lf 139654083887216) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 101165136265224) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117108525670533) (lf 136347495333912) (lf 107764488208452) (lf 117108525670533)) (node (lf 135802505322663) (lf 918839882200645684) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 1103469879031496716) (lf 14832803997) (lf 14832803997)) (node (lf 3244321) (lf 111056043720712) (lf 3244321) (lf 3244321))) (node (node (lf 121506840682651) (lf 85769020932124) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 136351656640566) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 137999044706330) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 6493929535256949604372) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 126450682626059) (lf 1071957876451164182) (lf 1089541)) (node (lf 1368103) (lf 105560230330408) (lf 1368103) (lf 1368103)) (node (lf 1062970472097415308) (lf 117661435084876) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811059) (lf 134703328395332) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 17046757502) (lf 90166933454884) (lf 647199)) (node (lf 4228243495) (lf 981879282807029804) (lf 4228243495) (lf 4228243495)) (node (lf 135804250415303) (lf 8855446079352376918102) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114718399) (lf 972865486348091400) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615985488019) (lf 15435874328) (lf 111057654382666) (lf 100615985488019)) (node (lf 532539) (lf 17046683700) (lf 532539) (lf 532539)) (node (lf 17114521759) (lf 134699570298892) (lf 17114521759) (lf 17114521759)) (node (lf 3309867) (lf 666609716033650700) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1008892084880883740) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 1080969471201902650) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243941) (lf 1130522264463933472) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457383) (lf 7969687075554907602964) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 1105972) (lf 7453205266386399789082) (lf 13221798021)) (node (lf 22542605918217) (lf 963886874261880872) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716465226540220432) (lf 139652204838996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 1130534362850115672) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 1144040758518464614) (lf 7453367402570055188518) (lf 3288473613)) (node (lf 132504104607889) (lf 136350985551916) (lf 132504104607889) (lf 132504104607889)) (node (lf 53332287332377) (lf 1117019159479009382) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 891803990382395400) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 1117018059967332376) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705591) (lf 1144034160575987764) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1130511268542185492) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 7305604284502109274124) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777241) (lf 7822338307344378200092) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 112157300195386) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177933) (lf 1130500274633703462) (lf 16175177933) (lf 16175177933)) (node (lf 3473779) (lf 738671708118220820) (lf 3473779) (lf 3473779)))) (node (node (node (lf 106507) (lf 1080963975456096310) (lf 792721502327144480) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1117019159478976552) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14430134467) (lf 15033253984) (lf 14430134467) (lf 14430134467)) (node (lf 16712130775) (lf 720657306387382280) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 327704) (lf 7969876238833885413418) (lf 10134659219)) (node (lf 34638307581975) (lf 1035927976698888244) (lf 34638307581975) (lf 34638307581975)) (node (lf 190221619118106) (lf 138000520839176) (lf 190221619118106) (lf 190221619118106)) (node (lf 3326223) (lf 96764002959368) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 7084324429206577840156) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592305) (lf 1080963973643714614) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 1130514567211335702) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391821) (lf 7969759128750899150860) (lf 3391821) (lf 3391821))) (node (node (lf 1008911880453079196) (lf 1035922479140667432) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 58829979639883) (lf 1144037459110920250) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 138000118448170) (lf 69826438324303) (lf 69826438324303)) (node (lf 3473791) (lf 7969849205141493235732) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597573) (lf 94560953106443) (lf 6494001593950499291158) (lf 1597573)) (node (lf 55528357437477) (lf 112155286781992) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 136352327729216) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792662138928) (lf 134704671424600) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552966797) (lf 1035933476740448320) (lf 765702103586127908) (lf 112711552966797)) (node (lf 792728653582860428) (lf 1116987273641361452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 8486484170782192386124) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056429) (lf 972859988789870600) (lf 2056429) (lf 2056429))) (node (node (lf 116558232961156) (lf 116553870163992) (lf 118759604682840) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 1080969471201902644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603739) (lf 1103473177566429196) (lf 17114603739) (lf 17114603739)) (node (lf 3195173) (lf 5534689831825006821388) (lf 3195173) (lf 3195173))) (node (node (lf 121506840682645) (lf 7084369465202851627036) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 981884781439172662) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 1130493677161185312) (lf 131407143526567) (lf 131407143526567)) (node (lf 3318163) (lf 7969669061156398088212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 136348770959400) (lf 7969876227838769135638) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 14227767336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7449747535) (lf 13691076684) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1130514570432561222) (lf 2056437) (lf 2056437))) (node (node (lf 1187975) (lf 1144026464867303500) (lf 7305676356389798494246) (lf 1187975)) (node (lf 35737416622121) (lf 94565114003500) (lf 35737416622121) (lf 35737416622121)) (node (lf 118211661586583) (lf 8855446081551400173658) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195139) (lf 792723697592205320) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1080976068271767576) (lf 1071975465952804952) (lf 963857191810515078)) (node (lf 532533) (lf 1035940071326974004) (lf 532533) (lf 532533)) (node (lf 1144037465285836958) (lf 1130534357749841932) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3260721) (lf 6051207673089068548108) (lf 3260721) (lf 3260721))) (node (node (lf 10805829783) (lf 1144000075715264540) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 14362001466) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243881) (lf 1130496975964553252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457387) (lf 6493974571253223391252) (lf 3457387) (lf 3457387)))) (node (node (node (lf 319495) (lf 119856096297012) (lf 7969732114849716273178) (lf 319495)) (node (lf 57727112241161) (lf 1035947767908483112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 131955757547606) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 720652908340805640) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 1117024658312331376) (lf 8781559997477323096102) (lf 5435957257)) (node (lf 131954281685136) (lf 8412670155297269645356) (lf 131954281685136) (lf 131954281685136)) (node (lf 136903762043093) (lf 1117024657037197418) (lf 136903762043093) (lf 136903762043093)) (node (lf 3326217) (lf 1071947978161569800) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 1144050653250650136) (lf 32437673631771) (lf 32437673631771)) (node (lf 96114251527134608588390430) (lf 1080990361923141684) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15504023779) (lf 137998642053140) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 6272613637970259607564) (lf 3178821) (lf 3178821))) (node (node (lf 87046200935750735069642768) (lf 8412670146501176623132) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 127007486173379) (lf 1035944469373550650) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906480301) (lf 1130512369261789222) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 6494001592850987663380) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1155211) (lf 1138746) (lf 1071957877122252832) (lf 1155211)) (node (lf 94569476931722) (lf 139646433312808) (lf 94569476931722) (lf 94569476931722)) (node (lf 8043744303020015894674) (lf 15301689444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783927) (lf 792714901499052040) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403111059) (lf 139646432772120) (lf 93465468338218) (lf 10403111059)) (node (lf 105015777091763) (lf 475188) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569883) (lf 138001863180296) (lf 14698569883) (lf 14698569883)) (node (lf 3211543) (lf 130854232637448) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 9371720694350722990108) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389089) (lf 8043645207327418089526) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 1130534358420930582) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 882806691430170636) (lf 3244369) (lf 3244369))) (node (node (lf 1335331) (lf 3892740136) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 126450951569466) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735783) (lf 138001058758704) (lf 140203907735783) (lf 140203907735783)) (node (lf 9060024344) (lf 909808493958610964) (lf 9060024344) (lf 9060024344)))))))
set_option maxRecDepth 524288 in
private def p37660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c15e82a1050200bc9038d9b00f246f48dd80e11b7647fc71251bda43e01fc1408025012e10e40e780cea3770aac02f869b0176478c37883750d8a0db439282f3047d462e0e7921f045e0a5c70682931bfa0aa403d82830d3647cc0c0920f1b36462c8dd837306de0c541ba8d7f00ba06dc8f251bba3e6060404b8e25237636ec1bf81f2a377487c11782971c1a342c1498dfd1bd2017c8c582a900f60a0c34d91e923760db41ba91e493e727cc390518ba43e08bc14b8e0d2316019410391bd049548160db812ca3e71a6c1b7920523e548060ca920ea377487c11782971c1a096c1498dfd040a0aa417992012375489e164917b047d48963f48720a40b074490f822f052e383434d836f0716481468551ef8d36073c8f7836ea4471fac385521f8d36487c910c1cf06dd487e11791ef243b1a7c90dc2a3054e477604191dc812f08bc34f869b017a03041b782d1012e0a8c90cc2a723bb08241404097845e030434d836f05a238341ba91cf018602f4141869d012e039c2078e531b760e2c6858e4d23d20c1402d807d1bd20aac12d91dca42f1fa43b152158e161fac377521383821a6c1c0836e845f08bc71252118d360dbc06783750872077405d91df0e25483e34e920d810205ea8ecd1d9030a01fc69f520b8d360dca8e9c6510c8a018c032832123a508be34d91ff045e38341be836f2413030416c51ff8d3607041bf836e845f47b46fe822f050a374c1448d3f009e01fc154869d1b7647a468592050302028406091cf02f60bcc18383051b3635fc6f480f5040a47fa902c1cf0d360dcc1b78307060a0dd46bf8de9029a4812903c1c72385481612d80e123d2017c0ee87170d8a480e36c8072a403017c11f87210d7a1b5406e91e923fe0534001806ca3ff017c0a6825b025a08fc8fec7030f861c9a8fdc12d00da47e637e89f38fd21b52117d1f51c4a0df470681cf045e27cc34d822d1ba609546f491f7860a0dca8fac1cf0d360dba8f9cdbb06fe38928f8c7f10fa147be1be8e24a3db020c13e51eb8d8e1ca2117c1cf0d3608bc1b7481d8fe61eee3f687ba845f38941ba89f913da208413e8dfd04e2207440f822f06fa38348f2d1dd1ca52a5e183813c8d831ca405d86c70de908d634e91e4845f47a46dd822f1b3606dc6bf86c11c4908b6116801d04691b0634d830706fe0db2117d1e91b7606bc05880ab13e62a5c34e808102f605fc0c98181032a006c01780ef01fe358469f8d7f0082022c37186e50d821b1439d86fb23d608bc6e982210226052468551eba3d236ec0d780b501561a6c1b7837507020b2470651e9835e1a740d881b31b3635fc8f3c08123c902ce05a80b323a3081411f51bba37635fa4f9c9f323a647428f2c0ff02fd478e16491e181761ce48efc7e90dd9477634e80e505921ce435e86ed017610ec21e91d4a3b7038c72951d98302060c0c28d611a7e475e02680a0a3ab39148c18e4ca3a71a6c0648372a3a327cc34d836d06e6072c0e08d7f1b76342c0a688ef1c4a0df4706825b04c237a48e58dd2a39f1a6c0608372a39b01948e5c2070495462e6f4825b1a1527ce685918b13e61a7c32686450c7e16142c18e590d2a015c18383051afe37a4115825f005e23bc0a48d610932047a3e6c7f70c3e1b3e36787cca3930e2c1b7518b8d3e2b5c8c5862515a9462e8c58e5893e7191431f89f30d262b5a8e3c01f238b00cc11549f3a37627ca8e1c69d238302040bf49f3a37a395c34f864f0c9a191431f8d7f0b0639642d689f315c71314226853c93e71a7434d89f3095239140e7844d0a8527ce57185c113e5451e3309146a37f11341f351bd860a38928ddc3071c4946e634d8611019a0dba8dbc5ff0d71084e32f84df0d2d084610882130cb1465e28c91968da312243c5868d0da21f9a8dad1a30da71b4c3f751b3812a10da8d8c6610d6146be3ef87458fda1d12369c6d30fba1a328d6c6790cb60c9c34b4a9795760ce454b51ab8cb61a4a8d4c6610d19469e1068034a34b1e2424451a38cda1ac23a6c7f10e9946863c387ed0f41467e23184888fab1f5431d47898fc61e228cec69b0ce61ae23cac7f10f29466e0f785548d9b1b343a782fc8f1f1fc43c7519985ae033a8cbc1eb012a06a28cac12b0955464e28a85db077610b23e3c6ad0c3a1fbc3f887c6a3231a248c7c5490f471f843f187a2a31b19742c186a70939462e2e489f0a31311842435187803600c41e2518581f604628acc39d22b1460e0428447073a104a8c0c0f7023145fe08c802f046145f6165917b8e421fa439c51798d361aa28bbc0c3019a07d28b9d16322e613128bac7c30e0545ce0e191630cfa14fa8b8c0c7019600d2106c20b041a19628b7c067088e0f928b6c08522d7112420951698c4a459e22880cea2cb14442195163838614ea22cc43b08b107f6288843683ef07f406081f68d33196c34c51618cb619cc34b515f8d3630228aec76322b71fa43bd5159810a111c2055157838607d42a886a88a7b019c1ca83e68a7314f406685388c83193c32091558a321aa213dc20f04f5454e345857522a31f7c3d5c7ed0f55453e2ef914d8a221aa28a5c3f509f145262d38252a28f1a2c35787dd196f1fc43f74179820a05e2653cca7195a132c65b4ca7899e1354653514588e211cc01a51438bd217ac05d4253841e094a8a0c46709e5) (ReplayFast.packedGroup 6 0xaf435e5233a47e17e602f86f30e4e02ec2fc82468e5f1fa439748ff86722a8247dd2c3254e348a362d1831c8d1af6968822f24ca4ac435e9233045e499495892d10d7a03843628cf500f628a4400c25d1a111b16041827d05020a0c90e8293005e07fc9629207237601e467546bd81c2096c35e8083050200bc01992070d8a4b4c03c8801029a358a362c69d087210fc22184131c8d1af612d869b0d8a1af421f8443088a30ac6bb814d11fe17dc47d4a7f8d3a37d48c18df28d8b01ec400814d1ad51af612d80e100be0abc34d80bb0dda1bc435e86c50daa1c945148d6b029a01b447f88fb000a17cc1204a2980be0abc05d86f10d8a1c9437686bd0e721a6c102926b23a246ec2c682f314520db453f83750bda0b3a968d26500be08bc157884b0d3a1a6c326864523fe48d4677825b25a236c48c185b51b5e11142cb883714e629e496985e71b4628a494e52d180be0abc03e844301761bb437886bd0d8a1ce439292d11b464b4e041827d05020a0c0ff91baa5a3017c157869b0b9a47449358a7f05e617b41b68375059d4b3e1028597048d4b363ed8724a59735ac6a58cf52593052409652c781ba035c67252c584aa096c67852c3851a0a246df52b18d364ac2960c717257f1f6c36c52b78d3a340c8c18d00a54b017c12d92a4a4cb1a6c93292b183964ab61838372a4cb212c93292b11ad24ab40d992b6a4cb01d403c807b1b0a37540e39264a55b212c6b4805d045e4ad415780bb0dda1bc435e86c50e261c0495692b7a3fe3682956d2b7255a017434e869b025a04bc17984a706da0dd40f192bd8a8a14e295dc5cd1bc14ae60a681dca56f053467952b5887e378a959c05d0176495409a52b181ba33ca956c0ef01ea4ab2957c0e501754ab69038d84a55703341b94c2b8d3a460c7204a3b8d3630ac51d85ed18614aa60d981b71b014966398925905954a9e1428d1ca54b00ec03652a38d36194432281c123fe0c841b952a19bc2165c71f529f8fd61b8a94ed1e105954a6e17991d0a5331a746c28d950b2e460c6c95297996e1ea294ad2691c814a4e2ba91f18c7647c43d45291809e0282947c723251b1fac3985253a4a61c92945c1ef07154a2602f926aa4d3113493452878bce3312942cde11a0649ac06e917ca50706c40c280bb011a4a0637687e90dc149fe34d8c050bce2ffa93ec0390d8e01c412086d5002a1af43b183d4a497110c2228e3e8d971db405d86cb0ded1b1e39087290d7a1b1c36a876b249549ee37880baa4f34914157869d248e361c6f98df719ea111430c8cc31802059c93bc0bb0dda1bc435e86c50daa1d9c925d24b00e149d605d83d50de249ce3ed8766a4e30a4c13e526f80be01846ef4cd580f60abc34e926f087e186466a8cc3180209bc16587390d7a1bb439080bb24d6059c6c2526f8d3a1a6c6f18e4124d6111439486c70ed60f541ec8393094e391c2248542a4db07fc140526b840a0902934c69d0d3648ba933c59707a949968e19263805e0a02930c05f047e47440ff82811bd537fe34d82f31bfe0db292fd2011b4948be26185429bff0dfc6ff522b8d3a110c22291c99c0a460c7014235810208d2425d1c9243a47b4915884b1bdd34a6380812c909748ac34d884b07164882425d22f045e4724915921d0d3607041b78373062a212c694525d94f609bc516524f80da000c096521fa49e02ea425cd7105120ad403d8065243e06dc4255251a4a248ce21f8d049097017406b828906ea0ad403d884b24ba033c21c9232a4bb1a7434d80c303e214fa425c0851096173470c521f86ea36348e1920f003600bc0c0822b1b8a035c021921f24b7022c16486e324b31fac39d522f9bfe48ae34d830523154726032922b040e48bc0e791c8a4af495405d524da49a02ea616c7db0e0128ee34d8c33185e17cc6164a398d3628dc51d85e71471495638092538fb61bc2926c6f3247f45d409651c9a39248ac03f91f300ca08bc34d836f06e6033c1ba838b062a480491f8283248e49346ff82af087235c402e925301ba48ce05d86ed0d7a1ce491982cca4a7017421c9251855e491468280bb0c32493e37a82cd0e831b1c3a0524d9ae206dc6c6524b800e0f52924c5cd1aed491e03c807b1b0d491607280dd1a0948fe103804f045548ae03f91f300ca08bc34d81cf06de0dcc1ba8305062a47241c580cf240248ac91f8def1ae237fc6c682b5036e01e421c805d23c6039470e52439b1206dc6b6523f9bfe48fc6e2524180fe06748eb523f850a37ba91ec7e90df948ee02e803d01b6053491cc06d246f02ec8efd1df0da948d607080e51b6948ce30c8e1ca4630194917c305049548b63e1870ea4571a6c1b983051b8a487e6ff826119f5472634d80c101ce4722514c69b04de28c42f98a2893ef1a6c4fc89fb0be627da8f7c69b2317073c1b9422f8d3e08bc90f807f2316025c8f79229854247ce1078280a3d31a6c1be91e5860a0db204bd18b1ba637a404b82571a15025e8c58dd31bd2080402f822f05061a6c04b80ab016a06bc8f48dbb242638341b9836f23b70bcc1ba9226a37b45ec1644097a316374c6f4820100be487c03f8097045e1a6c8de8e0d052237f403d82b123b6073c1b9836f05e60df411f87250fb6474c37880cf087202ea8edd1bd1c1a484c8ed8dbaa37b462c6e98de90402487c03f822f0506)) (q (ReplayFast.packedGroup 6 0x37aa9a3d3471b354ca61049328a697104c6e5534980c6073425a813ea68f0cd46fe53458826381299cc1b900f24ce29a1c23126830824151533f81ee2a5a99ec75b0ed94cee03f829104f94ce61ad816b266f1d643cf8710a66b0ce44d65281a50202ea999c04f0526082411553318dde02ea90ac335017648540b5532f8176116c8ad86ec8df300ec02d80db030601bc37c8112a65b37ac19a8e00a3cb1a6c8f2532b810647ca994c083051e09fa57cc2072461224657c8890a64f0ce45fd49f980a627e2992c33502d54c8e02d80d3264535460a48d509a8f00e401d8d471a1e48a46a65323811601bc990d2bf0dc94c7e07a812ca63b0cd4139531b966e0ce45e7530f81d64c3a98cc69b262b071c1b7530f837a470c011802f046a0204328864524264c3c192531388c6121a984c07b04e54c1e19f8afe922b1d44349891526124c4c98a9306a62f0cdc60d5315846a020432886450d3e06f48e1920100464bdc18f832523e60a8c0758383261f0b7c067824d0c021a7c3125309922a1a4c0409307037a470c900802f2611245648a930682f70204350869d05b20304074817b1537470c07c81ac922b1a4c11a8a9b261e359c040869d037a05ec0c98d4702922452987c6930ea24c3c1159313846a1944322802f040e481c192531182ae05446a0530f81021a8434e801b00a6013c0be817f037a06b2986c33918112a6e9838a091536087419d8b0c95371a4c040821b037a48048e1802f26122a6a985c339157d4c2634f828105494c1e34981c90d2636e448a530580b6036c0d981dd025a30b438b51f58f861cd26dcc0810d3a05ec35091c301f206b40438235236235040a98d649b6f099c6dc814d1af91a4e67586931b1228241338d988d2733ac34992ed0d261d4432886451b6e358c18f83831b02053448a4db79b6e2822349ca090d2636de6db875106123632349c69323ea4c146b1814d1b0203ac0e1855303f54c166c7892b8d3624aa981c7370f3e1ba297fcd83252303a414b82d88d2718fc3228693065a36324ddc339137548a603f80e9052e4a428efd2131b1136de6c2895b84be3662495c95b124a0d444954915924a0ce448a472d8f9e1cb25b1c0bb23be01ba57ccaf91aca05646744af982a2053c67748919af636dc0a68d068ea32f2457c8bc90ea21a6c1ab8b628da3118c26c86d090031e8c2a5475194121d4440092f91b1e38449148d53124a0ca40a38891070636aa914c0f91a8707248e14891961a1a7c700838925fe06f49008dc7054e087455f48018ea22c34448889314121a6c1b6880125be1a846c68d4306fe069c4dd810b1249200634f91bd1b1a482c6c493031b06087412a880124523612981d1bd241636248e593051b09482e34d837d06d91d463a88af986722be258ec6610d151d4619b8b1d0ea2384490581c71b191d4634d875126060dca982c25b19d54c0e0e787518ea2363c97f8e0107060724932c0810d3a05fc0bd86a1005e006c07c926504554bfe040869d0d3e0af41c481bd02fe4804017801b04560a041515265852e06b26e2d2651bad1d4619b8751163b0ce458e47fb8fe61e5e3f687968ea34bfc33682e514121d4417d87fb04ba09646e28dc706fa37023fdcd99260238c23a8c66d0ea21d743fd86b08fdf1fbc3ee53018d364b7a97fc69b16c70ce45b152fd8a961e8c34647e18fc61f8297dc6f501754be66c782351ae54bde909921ca5eb35c4979c2351b191e1e3f68786941328ac19c8a08a5d7104c715515f850237c25d4c37517524bac8af52f18c32301a977cba917694bb61be8d8c97531a6c5d4834d06ae30c25d4c69b17520d445c052eb86a62dd2974c1ef07114b9e33586b0a5cb30ac71552e39c56110c71952e1810209f296fc1c706e54b760ff827e846b071411a52d581021a7496a52db81021a7401c803b1a56354c96ac0f9033205f2920c0e7248146c60a681491a8a480468747ef8fe21fbc8d846f98df21fac36b51bba5aa46ea96ccd870b9a365296ac2bd25aa212c4008dd904b633ea96bc4510c214b5615e92d18d361a7c22892c38c5a1832958c0f525654ab615482ab1ba947be228853e900320048dd91ef060a33cc1338de6a3ff09846de51bd81f2481a8ddc9ed067227a24fcc207045527de19c897493eb030406291d6903f207c4fa8d0f030634524fac18d030a350a40fcd451b02062468c4801a37a27dc8ff91ed0d4248d4400801b240e491c54b89f913ea096c9628cef19d2013c02981a919ca339c0c6814711c9200640f8801152f018c0e58a96900347b440f9207248e27dc8ff9235237a27e440089f493f333d46d18d6b04b6053447749f58556017c34d8205237610e4308860d0b1a184c8be926a903f073c0188029005e27dc8ff9235237a0aac11b805f23da1a7434d836f06ea08ac96289f513f2207c8f1843907ee184430684130b1a184c9428df4a37b47fc15591ed0d3606bc055923f06e60dbc179830706ea4aa48e1802f003608ac96291bd01654a9e6d881b31aed2a6e55f8339153527de4fb89f91003096c40049f78d7a06bc11782ab046e017c8f6869d0c9a191434d91ff247e173495392a9238600bc00d822b258a27da954d2a91ac606c46b252a78d7a06bc34d92aca47f06bc6d181b10366361c11a8d6a93ef27dc4fd858d0b6a179c8c192848d7b) (q (ReplayFast.packedGroup 6 0x12cc6d8853907ee0fd42a28db501be02ec37687e90ef611525d8c1c31b012e8617b8ba0974b0d445b44ba18d362e665b4835117312dfe12181c31b41256e34e869b26be0d341a98bee8f031a7434d8b7f18520d5c5d84243839e090a39fc05302310d3e14189f4857f016c12b803d00d9090e15f814d01b607240d7805b069e1cfc9ba82431b1e380407a931f260a1bf40c081850fd234ac36a806f245200f46e34243835e0d3c39f82bf029a036c0e880c500b60adc8fd825704be1e0413e895b01ea4c7c9828701030206143ed82430eaa0e241ad83351a4648a46df495b839236623c0c73f035e05341a780db056e47ec12b9375024a19443228325057e0724066869d0c9a1a6c3c089151b12360c9948d8704860b4c3068d9b25b217348c192990b6a2e9c2f38ba48f0306bc0a680db056e47ec12b81d1019a016c34e869b00f203d498f93050e061c043e187db04861bcc3aa838905a602ec1ad860d066a05949be8b9f0bd22e8239fc34f03920afc0a680db035e016c6c28ddb01ea4c7c3c093050e0234840c081830fb635243aa89f50e7e37541598355866a0d6a1a7c1c9057e0d3c6c28ddb030e0d5239fc28300b64cec1498dd71b7a0ab4130803d059201b495f873c86ab1e0469081c91b0a0afc0a680db035e031402d81dd0db21c641aa83350f86375439f828104fa4cec10482831bae36f413082c88f0307246c28079057e053406d81af018a016c0c281dd0db21c6419a87c31baa1b9c13e82830072022a36cc0f500f21c540b5434f83a207240a680db035e016c350869d0d360bdc6c780f5069e06040d381a912b6077402683890e2e1c643ed87c30db21c043c0812f094e14e42a2806f0182031401e803f1b8e389c14b80a505b6105421386131c5a1164715434f83920bdc6c780791bce036c09281af0182031402d8e2d0d7600dc01c803d007e34ac6e38e270142028c9148283084e4d4c715825b055610ec8f142bf829a036c09281c9035e0304062805b0d360dd415f82f306da0d3c17b8d8f00f2256c6f38e2d0d7600dc01c803d007e34ac6e38e27014648a421393531c56096c155843b22bf48dc03946bb8392363c07a8079029a036c0d780cd0192031402d869d00de1b543f486bb0dfa005c097838d094e104c715839307ca38a26f3c0c503fe08148af495b829a036c0d781811bce077c38b87db0db2256a6f3c1c90d360bcc1b682f71b1e03d40a681af00b61a742a28539094e04bc37e87e90daa256e35081d1039206a40c0869b05e60db417b8d8f024a053406d805b00de01cc01e825b26ee4d4a38ac69d0d361c3438587db0fd61c0438a936b025d0d3e1ba869b057e0bcc1b6814d1bb60d341a98926857f0dd40a680db024a07240d7805b069e090c6c28079263e1bf438187e90f861b8436a86f312b602ec15f8dbd007a01b41328de6857f036c06080c500b60afc03680370072348491480a11bae0a4c95642bf8392361403c837501b6030415f8dd724520b646908283249f00e49bf495b819a1a74328864d0c8a1a6c95a8de90c22073c1928ddb26be2ea41fb8de1230616c2121c14d01b607240d7937525fe36241218d832652361c158895b23f5090e0a680db039206bc066805b0d36095c10091fb249e0ae43cf8d9b0e52090a97fc1af26ea4bfc0a680db00b601e498f86fd0e061fa43e186d50de61c9c9ad8d2526f600e412b806ca6eb053406d825b055647ea9adc05b029a06bc98f87030f861c9c37e87e90daa036c066869b26ea4d6c8fd806d0572001401e937d0487090c9c0c58d0c214d6e12b825f26b54dfe0c2808aa6fb37f49948dd2a6eb016c0a681af263e1c0c3e187350e4e1bcc03c80db019a030434d8205056202ec123858d05b21844141827504e617d419a81cf1c654bfe0a680db035e016c97f8079263e1bf438187e90f861b54379872726ea096c12b825f26f64a446e8537b835e033434d8dc1040a0ac405d8247245616349bcc6111c190d3e1ba81d103921a840d4834f25fe01e435081d1039206a402d814d035e4bfc98f86fd0fd21b5438187c30e4e4dd412b825b0e021f6c38680f5030205ac9bb8dc104d6073c9965377a6764a446df81cf26a2371a9bac14d01b606bc066805b0d3647ec03682ab05620ae4002803d1b82090c99d858d0c2237f297fc14d01b607240d792ff23f60aac1588d892676361a97fc1c904b6095c97f536b83be4af625392bca5ff4bfc6c44ddd80b601ba1a7c6a103a207240d48181029a036c09281af019a031402d869d1b0a01e407a931f0dfa1c0c38087e90f861f6c36a86f30e1a05ac0b6834f1bc2103c213936b1bb90d3e03c81af0ca219140e783251bb62ea41a783f701754dce15982a91c014dc62d38610a6df00e401d8d2125aa35229b6c05b26d700fc0375369857637f29b3d32b239636fa9b2cdbf247609946fd51cb8192472a721c5a71b92099472153638b1a0932936c0c523a208fc9368d6aa6c303148e8823f24da368a8fdc05b249e1e7c394823f002200148fd524f80b61b74382924ea4a7494c122535f8d3a1a6c5d1835116dd4d766d891831b5d4d6e6e893291bf54d666d193291b3d4d5e06d80df1b694d561ba828305b14d4e70082f71ad94d4607a81b700f60cd417b816b263e4d3e616870ca69b2ea45da47378f3e1cda6e0cdc123ba) (ReplayFast.packedGroup 6 0xf642538538985f1aec16080cd0d3618442c681c904864cac92381af00b637dc6cb81cd066a0acc6bc8377029a099436c8dcf030206149148d3898531a743bf87830fb61d6c3b386f707aa02ec1c683930566104c6fa46bb8582090c0e486bb1b1e47a46c646bb9742033434d860d0c2618442c681af00b61a740e791431c5a053407a86bb07aa1d8c3b487e90f861dec381845b257a04ba35dc007002a1aea613d1e91ae128e695f877e85830b0451c81cf1c0128e616080cd0d361a7c51c922b2586383251cc24326560b046f582b30392362419a9247035e033402d869d01761bbc3f5870b0e6228e470191831c0a2dfc7068c258b9a09e413b8011069205aa5bfc69b26e10fe61598335002600540b883f904f128e60e482432656491c1608deb056606bc02d80bb0de21f6c3b380cd018a1a747058a3907aa0e341c993449473033434d858d0b224de2160c0cd0d361a7c96182c086ef016c93b42c185822e841bb82432656212c50c82c10392491c0d7805b0d362dfc2f780bb03861bc46c08da307121f6c19a8bb9176a1d9c2e68a3896ff070c6dd437785820ddc5d04a398bde0334062805b0d3a17cc0e18db12306104c6d7838d07a917be0e18c28858b090c9958df10392491c06680c500b61a7401e8203002e09d41c685cd25d50b0612180cd0d362ec4306884b05820b141bd8e330c2e38c2162cbb10486033434d860d109607441c482c1058a4cac50c81c90d3e28e42f78d9b1bfa2dfc150820704864cac0e493471b3606bc064805b04963894179830906b635fc3aa814d01ea28ee3ed8d288bdf0724121932b248e06bc06680c9018a016c34e85ef23c6098451d824b26ce4bbc01982070b9a4d2a51dc1c904864cac92381af00b617bc05d86f30f861d5c37687e90e26074434e82f306be0d6c2f38693184a0cd40b28def03ba0c246db4a398392090c9959247035e016c6c78e330bde02ec51d91e28bdf1a6c2f485ef18610b16066869b0c1a0b141618c27147238ca613c2c3058a286c16182c5019a1a6c30681c904864cac51c93468583074412180cd0d362ec4306884b07124cac0e4869d23960b046198c27176e30bc1378d871be205a40b28357039a35ac925c14d26090b06995837b058249746f851cb84864cac066869b176218344258a1903a20e240e481af00b6472c923869b243e30cc5db8c2f0bee4d1c71951cb86f638cc8e5843f0886111497251cb86f607246c782432656491c0d7805b253a02ec51dc2610de2371c51d87db239635cc38082f3029a4c7a91bd24b1c8a11047265143839a35ca5d8c69f0c592e0637680ba96ff0dec19a8aac9477371c7088309239528669b982ad1be11c869238d87040a17e2374c6e905720aec6ed46e99bd20adc71946c18b2e378a2fcc6c104810d762e6833317d5090e12181cd1ad20d7412f8d7c86bb090c0e68d690bf207246b18079039e35cc15b81c31aca036c3288645064a06bc066805b0d3a193434d835d1752256c3748d7f0c22163412085b11af21ca48c1879f1aee1bd421d80ba8dd317e40e48d6300f20adc06d81af00b61ba4394879f0dea02ec1fb843f088a30ac6bb46e9856e1a6c11f834d06a628c21aec243039a35a42fc81c91ac601e40e78d73056e070c6b280db0ca2191419281af019a016c34e869b06ba09042c686e90c2235b46bf85971aea460c6bb844301761bb437787e90fd61b843988a191ad60cd42e682788dd317e40e48d6300f2359406d8d73035e016c15e838925de4bfc6bf85f5147517e606281ff040a0a046b5435d80b6090c0e681cf1ae607246b18d690386359406d85f900f20adc3288645064a06bc066869b0e521c843cf87e90dea1ce41ae935307120b3c9778613228618346bf435d839a090c0e18d6501b607246b180791ad2073c6b982b7035e016c394879f0dea02ec39287db0eaa1ccc37480cd0d3a1934322869b143235ac102833506ba09e42fb8d7f0c2216c46bc9183087635da50cc1c9039a358c03c81c31aca036c062827d26760a0c9278d108bf301e415b81af019a031434e926d0e521c943cf87db0dea1d5405d835b066a35ac1408033082635dc21d8d78848706bc02d86510c8a04941218b7f143248dc1a582b705ee0c942fc8bb126b2034c0e18b8126c23464392933b0fb6368c3aa8354a6b306bc17b82b70bf22ec402d81c317024d8439487250f3e1f6c36e875506b60cd49ac803d00e130a634e8443088a4d725c0c2f717620d2c0e183890f0230a45c04bb183922ec22fcc1c91762095c12d82f7056e06bc066805b0d3601e40e18da526ae4d64102833516f20d6c3aa87570fb61f0c39285f9048e4e046dd535b8b9a37c251dc2b900b6037405d86ed0de21fa43ed87390e4a0b3c12086130bca163451d52ff8556033434d86110c1a1634309824122f60b3a91bc243174128661218a191743070c0e78daa8fa71fb43e9863a94332dfc09286510c8a0d2c1928ba094231a6c50c8351142130a603c82f7056e04940d780c100b6070c6148891263e1c0c3e187270e6a4d8412d82571b4a4d6416c8e27840a0cd46f3c28304e530a60e180f500f230a46d78db5038606bc060805b0d3a1a6c06f843d01764acc37686f1094e1fa43ed85390ef61c942a2936108b6096c30982df1b4930a60e18079035e016c34e869b2306)))) (q (q (ReplayFast.packedGroup 6 0x6bc02d8daf1aea1b0c07a814d0e29351e9958df316fe2e824fac9f505660ad47148b7f1c6527d69958df11be62dfc6944169811207340e781610392090c9959247035e033402d869d01761bbc3f5870b0e621b0c8c18b7f0db205a40b5801101ea09e49248d7e82d3022436c86f10fb61c0437687e90e26073c0d7869d0d3605a419a8d471b551b6637887db0e021bb43f48713039e090c99586d91be11b0e6ba8df31c5203d49924089839a059404480b9069e1b0c2f7c5ef1b751b0e121932b02c22e8405c816302ca060416081c9248e06bc06680c900b6060c0c28d45087e110c6158d771ab634d471f922913ea372c141803d040609cc39987db0d861c0400b92e5071a129c1f24d45858a30ce21d8e52985f1f6c3614ba194fe110c6fe434f8302058416081c904864cac92380cd00b61a6c3088b7f1b5e35d46f98185029a309c698873324521f6c7219202811307340e7824326560d3c04481879a5236fa044c1cf039a0d3c0b2818102c20b040e482432656491c0d780c1018a016c34e80bb0dde1fac38587310ee218fc6139183030e36ec5d08db107f217341fe8277082a022414180a71a31309e0c08daf030606146ac8d31245227d46f38dc88c7f0724121932b248e06bc02d80bb0de21f6c38086ed0fd21c4c1608df11b4635ac6db922926c90d3e0c0816105820724121932b248e06bc066869b0c222dfc6d78d751be638a40c282b31a6248a4721923b1b910b1634e91d482c30724121932b248e06bc02d863f185e05846cd8d8718660ad405d41618d3a05845e081611a8a0d3c0d7805b058a073c5d086bb1ae50b160e18163058905860b0834f185e18fc0e482432656491c0d7805b1aae371c6a2834f05820724121932b248e06bc37787eb0e1605b407a8c271ae5355e0b0834f185e18fc0e482432656491c0d7805b02d2355c6e3c0bb039e36fe6f882b51c65355e1a781af0d3a1a6c37686f10fd21f6c3898701039e2e846a3d143029a4dac9724d45869e04940e5914282c305840e182c5839e06041a78c2f0c7e0b040e482432656491c0d7805b1be238cc6d582b50306061405d8d531a561bbc91489f50fd6371c14186bf0e620b121a7cc2f0c7e0724121932b248e06bc02d8d29017630cc0e1834e986730bc31f8243019a0324062869d1c6230cc209434f8392090c9959247185e06bc02d863f1a5202ec37887db0e021bb43f48713069e1b641a781c904864cac9238c2f035e016c31f8d2901761bbc3f587310e160cd46a2816a9a5f126427746d98db2368a40fc415081d0d3e0e482432656491c61781af00b618fc69480bb0dde1fac398870b0582030406480c503020d3c697881f1a8e0cd48e58171002203cc1398d57050601440504d479b46060c6a54d2f869e0724121932b248e30bc0d7805b0c7e34a405d86ef0fd61cc43858d2f066a05c46a2c013002209cc141925c9a5f06040e482432656491c61781af00b618fc69480bb0dda1fa43bd86d5058203040628df71b4606146919229009a028c6df8415007a11540eb806e869f06040e482432656491c61781af00b618fc69480bb0dde1fac39882c1057a059493692771a5e001401e8d471b7e34741a782729a5f0724121932b248e30bc0d7805b0c7e34a405d86ed0fd21b540e68d2f030e35946a28d41829201ba697cd410a8a090c99581c9248e18fc6948c2f035e016c05d86ef0fd61cc40b2926d24ee060437687e90ef603040628d2f030e36d468c80a3082a11526a0c24326560724923863f1a5230bc0d7805b01761bbc3f5873102ca1bc43ed926d24ee058c0c087010d3a1a6c0e68539094e4bac6a08d651a8a05240974d4183064b946a052eb8392090c9959247035e4bfc9728d191b464bac6cf52ff9ad634446b392eb93ea379e1018de6a5cb016c0a6812ea4ef06146d18d9f04060a2c1394d2f84864cac31f8d29185e0b040e49247035e03040648055009a348c8e58d2ea4db090c1e780c90c9a191410385ab049949760e482432656491c61781af00b618fc69480bb0de61f0c3ab86f10fb61d9c16080c101920f54927c58d2457094416c82f306ea0d6a8e5c05b01761bcc3e187570de21f6c3b386ef0fd61cc41c783d50b1a093412881ff05e609cc9aa835a9c7300741264e3184864cac0e48e25922a37ee96c8d9a8803173420046d98392090c9958d87035e016c36c4db784864cac6d181c91b0e06bc02d8d23030a1b660e68d6b029a4c7c36c834d03b934a6159936898671bc43ed8767071a00cc02d936307a930c6179824a985f18fc614c445087a394a35dc14d0db118fe1608243265607240d780cd018a016c350863f0d3a193434f86bb088210f46fb8d971ca2391c0e181cf039a103c2098db51c5a35e41cb8335029a160c71c84370db22f140c085712452373a35dc0cd0d36183430986110b1a090c0e4932b248e06bc062805b0d3a1aec6178dfb1ca20acc05d8c290de2115c3ed84150ece103c1ea83931c9530be0e18c2f00b6031406681af04864cac0e492470d3618442c686bb185218343098da31b6a0acc22d80bb0a8a1bdc99e8c30985f016c06280cd035e090c99581c9248e1a6c308858d0d7630a430686130d3a30bc22d854518621d9c3b487db0f861bc438180bb0566361c0e685391ad6129c0a680f5025d30c602d869d0d36) (ReplayFast.packedGroup 6 0x1dec19a806f0d3a1a6c1fc8c291bce0d3c1e9858d082a0fd420c84a71c72224c13b85430506030c22880a51a7d4de61e7864d0c8a1a6c9bc8e4d08a24dee2d88610a6f30b0415980790372016c05d86f10fb61d9c37787eb0e621c2c37687e90ef60cd41fc8c2900de016c34e869b069e0f4c1fa84a704f2150c10284511bd130a6037805b0d3a1a6c38e8543094e0f6c2c686111ca51c762288e52869f016c34e869b07a64af422a42c1869e0fbc38e93790d7630a416082c4a6f30fbc53f843d1bed1c7634e8449010a104c01982810e394d7602d83d28e3b1a7434d806f089214fc2a2808508260e34207841507de29fc9ae87630fd21dec22a8df6869f0d3c38e843f0886391a38ec34f057606e403c806f00b61a7434d80bb0dda1bc437987e90fb61f0c3bd87670e021d5c38e932b1bea0d7c6f99269089a35ac2a180f5094e12cc09781511bf10d7e995805b0d3a1a6c1c9935d06be37dc6f5861908b64af41e9535d80de016c34e869b1b7d0d7e1c9932b00ca0aec02d869d0d36030c6fb8de707a6163425385390a8a094422d82f30c2617b416f837506bd1c761a782bb03724dc40b1935d03720aec03c805b01761bc43ed87010e3a3796037805b0d3a1a6c6ef9269089a35a42a180f5094e12cc09781511bc91c7615d805b0e3a02ea704c05b26a638246b6815102651c76041806f0d421a7434d869f04fa0a04141802503fe0824153871d089a150c29f80cf0966039c2aa471d8dda1fa439c871d0576380c6e4825b007a0896112833f05914d7604182bb00f206e402d80bb0de21f6c39283cf1b7a3784950935d1c0936f603c805b01760fcc6de8dd69b7f150c25383d29b7b020c37687e90daa016c14082091b7a00f4130807087e7020c02d80bb0de21f6c3b385971bce0a0470381ff1b7d058e041807900b602ec0379329267609f41408283004a07fc0b18d1d07e638fa68ec6a10d3a1a6c22685430a7e033c25980eb0aa90fce37787eb0d7e1bb43f486e100f2016c6e48d31007a0fca0b1c07900b602ec37787eb0d7e1bb43f486e11a3a00f49bc8de11a420e4c0b1537980b6165c12b85f89a3b1bbc3f586bf0dda1fa4370807900b6372c68e83930072058e0b1808aa6e30aec03c81b900b602ec37887db0ece01bc34e869b1bea37549bb8df324d211349b88d6aa6ef165c6f38df6869f0d3c7268c331bfa020c8f98de906961ba40dc807900b602ec37687e90daa4d84706927184b649c29b8c54301ea0bdc25392b2a4e3020c02d8071007200f469f92711ba54d8637887db0e4a37f404191f31bd20d2c374806f00b64df412b8201050208fc012802f05e60bdc09e8d7e869f06e403c806f0d3a1a6c228853f0a8a4d849958b7f0c1a37cc9b48613069e1d8c3f4877b08b637da9b5c2f723f54da69b28e3f26cf10ec7205365888210f47235363855a0adc6eb536180de4d64968535f8d361a7c961535d8502096c0ff8240869f1a7434d806f08a2150c253805b069e0e4c1e953598d3a1a6c2288543094e14fc0dc80790d42193432286110b62019c93484b30aaa03ac06780831bea37546fb8d6b056e10ec9abc0f505ee4aca9aac69b0d3e18643148c0b0be6301a9a5c5b5268b165c5ff43f3a396022c1f9816382c6005a992ce2d260b47a470e52ff81860b7a975c0db01ba037c7168e0724ef484c6da4dc59b8a3762936ce2906de49761be8e16a49301bc34d91d79bb6475c1b7520385e60dca8ecc39701d210da36cc6d90825475e1be8dd89c6708bc71951d580b637a47068e3d04b600fc03851cb8072023a8bdc59704ae0dda8a1c3831c313016726864d0c8a1a6c2da92a11809390e12d82cf22f64742718c25f0bf1379e21d805b07260f526e3c05b07a9349606e80d31a49090e12180ba9b7f096c2fc4d45a3320df48e94d35894e04fa613c05b03fe005410283d526c637825d0c1810186031c0c181851ab6475c69a46d9804e033a361c28523751aee041828100661a7422584128c7f039c067434f80b637d4723808323e6037c1a745ef850237da1a7c2811bc2082415b8dcb0176095c01e82438de24afc038406f838601ba0b0cb7f1c8101be9ab82430392033434e816100de364c8c18b7f1c6101be0e1806e81130cd40b8406f811205840e482432656491c0d780cd00b61a7434d81cf039a27d41a7806f0d86460c2f7863f0e161fac37780bb0e2a4b8c19a8bef17d61aec2fb8dba8c7f05b40b780f5066a35ca2f7c0cd048605840e789f503924cac92381af00b62e8436c80ba80df0d3c0e7808902c21a7434d81810c7e01bc2f7918325c60cd45f78beb0bee35122f7ce45246e0b0621f8c2a80df060431f834f019a090c0b081cf13ea073404482c103924cac92381af0182016c34e80bb0dda1bbc3f487eb0daa1c2c39887710bde309c8c18db701ea05c419a8dab1c560534200800700dd36de6b98d7707f21002613ce29066a309a31fc34f019a090c0b081cf13ea07349958ba10c7d0d3e066824302c2073c4fa81cd26562dfc6f986c31c520cd41a74dafa3d237ba6abd32b1bdd17be6dd8e3323b20cd41418171002209ca0b4c6f7017502260e18161048606bc066869d039e073404489f502d2351c361918316fe4b8c19a87150d7617ba38acd7f088635da35dc05b0d751b0e0e681cf02c20724121932b248e)) (q (ReplayFast.packedGroup 6 0x1934322869b0d3e11342288e3302c638a472b8a731c0618a442586191bbe16d412d8a7994ea29ec2f98a8294e701bc34d8287089a49b40b1c28708a238cc226864d0c8a1a6c34f81631c5a301c70386291096378c2da859704b629cc53a85e714f1301e037869b050e058c716836f06fa38720b1c28708a238cc224869f02c638643149203109638ac70085cd0c320ccc603520388a21a7c70c8629050e38cc0b182b50892113421c807902ba016c32686450d3616d466a85cd23ae02ec0b38daf181217b46034cd580de016c7028de12542096c66a51d78de21f6c3b386ed0fd21dec02d869d0d360e4c6f383d30b2e129c6eb85390c3238e270cc2870892475c9018e2b23d23862901d203050e11447198163249f17345e452038666058a8ebc28702c61124037869b2406475c715836f06fa38628ebc4510c8a113432685b5050e38cc037869b0b9a2ffc2cb91d6a4070a1c2288e3302c60ad4224843900f201bc02d869b02ce02ec37887db0ece1c9492482050b2e379c12392031c55058e228828702c6493c995884b1be1493e228869f02c618a41438e330892113421c80c702ba193432285b517aa09f41418d1902ce36bc6dec59726aa375a6d7d27f18013466615807900b636f47028de104b6186494e4c2b855e0ae46eb4bd580b637ac6ea825b0b2e49e20b1c28702c64cac6d78df082c70a1c2288e330892113421c80c700f201bc02d864d0c8a16d4615924f17aa058c99d8df11baa484c15c9377247e1b2a0b1c2871a56058c90981b11a312f56350869f010e10642198bd4a49f1a6c6fa92a11c5609f493f836f05a630025eac69b17ae2f642f98bd498570a1c21c807900de1a6c0b3816518560b040b1933b1be20dbc1be8dee82c70a1c2288e33089210e469181631a4130ae14384511c66112421c8df51bc2058e15c8162858300e41c98419011a1b9437187db0fd61d9c3be834e850f01bc14380d101ba034c06f8e071c920cd469c807f0582395c7288c2b249d4b0e17b92958b9a2dd2927ce57069619443228e411c8e4a547188de300ce0c9417b8c2916ea17347294e57889a3902160c28701a6037c69c807f01ba381c724833501a201bc3268645079e0b04728892b1ca616d46f18597178d394603280ce858311241604e499a724cec6fb492b8c9a191434d937a85830a1c06f80d301ba02bc05680d10372016c34d80cb08a21c747238e071a720e4c99d8df7066a173460482c1184a1fac3b2875307aa16342f68c07245628ac169806b12553096385873118490b061e7864d0c8a4d2c6f1428780de1a7434d828707de112429f82c11c9224946158e4f8d361a7c21f92c305893926160869d0d3601bc14384490a7e1a7c222843d1ca6249496142c18d3a1a6c0378287089214fc2a28543094e0214209838d081e105416082b3037201e402d80bb0dda1bc43f487db0ef61d9c9ae845518552496042869d08260e5c013840f0d3e033c07481fc850f0b0419a81b900f201bc02d869d0d360a1c21c8543094e4d944928e3f00ce49a42598d771c9203d40a8812f0e061f0c39a8e4f16fe393421f8e469c9f35dc21c82b3069601bc32886450d363784192820505ee09e44388b7923f617dc12d8e4d18523812492c2c1050e4d9419a843b07ee1a7434d806f0872150c0378e410966249471881511c9d382e1bd8bb498531934322869b0c2234742d8445980e64b040f1428785820acc0dc807900de016c34e869b01761bbc37887eb0fb61c2c3988701050e11646128e3f24d211346bb854301ea129c259812f02a2392222cc28705820acc03c81b900b602ec37887db0e021bb43f4877b00de1a7434d8ba10a86129c60286071bca11646138e3f24d235da303c69d0d3601bc29f85450c0d301634e869b00de2e842a184a700b6391461484b301ea04bc0a88e568c0f1a6c0b0860d0c26116a22cc69d0d3601bc5d0853f0a8a150c25382c1056601e40dc805b01761bc43ed87010dde1fac39886ed0fd21dec19a8de5040a09e41fa8c271852301470586070c261164718d2951af1382e02d858d0bf2096c12f8e0a985339149348d7e984f06e403c9356980b2e8402d80bb0dda1fa43bd834b00de19443228c05184e391403392691a3a0c946bf82f710e1309e02d869b0c2216347188e50980b1a7434d806f174214fc5d9c54508a92e8622684511c890a1e16082b300f206e402d80bb0de21f6c3b386ef0fd60cd4037869d0d360a1c2a184a707a61cc43858079002600540b58889869209ca143c2c1056601e40dc805b01761bbc3f5870b0e6230a4612888900ca1bc43ed8767066a391c613827305062e841438e049743030c03280790372016c05d86f30f861d5c37887db0ece1bbc3f5870b0dda1fa43bd8ba1249e371a5d0c0c300f2004c0b5818117420b6c6d886131c7245da444cc290bc60f3c16082b300f206e402d80bb0de21f6c39287670dde1fac398870b066a01bc32686450b6a30946f08c05254208142fc824724fe2224446827304b60d4c60082831c0a38645d98383233236c46e38ba1002605aa612c335056606e403c8c2498530b0415980790372016c05d86ed0fd21dec037869d0d364de46148e4d08a2183429f86131c8e38e62a2845a9853019416082b300f206e402d80bb0de21f6c3b386ef0fd61cc438586ed0fd2) (q (ReplayFast.packedGroup 6 0xa1c2cb85b50ec6331466087e91a6b179c71746f782c601e42268451089238a47198e2b0b2e0e4c6f38dbd0eca1fac3b8434f82c601bc1a78439087a10fc21d83d705890d3e0dc816300f201bc02d86a10d3a1a6c1a785430a7e129c1eb86e901761bbc37887eb0fb61c2c39887710ece1c0414386f7180a3794033918324d212cc6138db70aaa4dc40758d318106033a37bc69d0d3601bc2a184a702c60f5c03c81b900b602ec37887db0ece0a1c37787eb0ee21cc438586ed0fd21dec36a853f0a8a377c7228455082a1bdc71f8a29810a103a37bc16300f21bdc20c84011a624cec6f9428780b60a1a1ebc69d1256019c8c18d1d26b20cd4442434f8372058c03c805b089a114422486e901761bb437786f10fd21fac3ed877b0ee21d9c5148ddf1bc237a41c983d7069d28a603c81b900b602ec37787eb0ee21cc438586ed0fd21b5432284510c9a11342da84490196058c69a8e3f14521bdc1fd4d3580f206e402d80bb0de21f6c3b386ef0fd61c2c0b1806f0d3a497419a817117d203bc00980f50b2e0f4c69a8d7ea4bb01e40dc805b01761bc43ed876726c24dc42cb932906ee379c12b8dca9c7b016c05d86ed0fd21b5403880050bf138d6041827d1c4f0b540674dc981d607d26dec40107f637c420c933b1a550fe637787eb0e621c2c0dc8079058a4d841fc86ef0fd61dc438581b90872030c063816300f20b149b083fb066a105420b841902de38f469f818100a2028a514c2b70186031c03c8415082e106471a8d31267601446f98e2701491bde0dc807900b6001c1fc80711be6095c9948dc88db3021436c43d7880210646ea933b1a410a1e1e783d307b20e341c98e1d254239320b1c28725d628a40b1927925a2212a0b1c6f707ae1a7434d806f02c614fc2a1828722ba1a845398e4094531bdc1eb925d1b7a49fc03c806f0d3a378c7038e411c62096c8c181b71c8e110c51492d31bed49fe6de806f02c6301a6ded25d0bc60f5c143869d1c5236f48c192e2a4bb1bdc34e869b00de058c29f8543050e38cc92e935ea4f30a1c37b8e2ca4bb1a84495915d14e712cc2aa46f787ae058c14386f71bfe38cc21f925d109638041578a72a4bb0a1c0b1869d0d3601bc2a1853f07ae1bdc6ff8e33087e4cac25380790d4249741b9921305e60c5493692778aaa12cc6f98d75056a4ac292ec28702c60f5c37b8dff1c6610fc4fa8a729bff01bc34d869f16fe1834714836f24ba18b237bc3d70d3a1a6c03781630a7e15142a184a7050e1a8434f86f71c6610fc6de8c070c5230ac53c9269096615546ff861924ee06dc0b38d6904b628b293bc619087e01e402d932e9c5f1dec22d4dff80f205749218d6d01ea37fc9594a798d3e18a432686450d36377c70185b504b6186453c4dbd8dd229ca603c69d0d3614fc2a186a10ca21914909836f06e615541be84b5064129ce1eb869d0d3601bc0b18543094e0a1c03c805b0edb38a493484b31ae638bc07a81b702a202ec92a812e8def0a1c0b1935f0be31a7434d806f0a7e150c350869f1256019c8c184b31a3a155403f92131a5610cc71584098832228a1ebc163050e17c420483d726be212c71643d7881217c40b1828700f2016c1eb8e33088a1b0461587670fb61bc405d81670c8a0f3c32685b50d3e378c31485971b5d0f5e0b185f108121a7434d806f0a86129c1438a7300de016c34d860d0c22184c2c68e2d1bc6381c37b836f04b60f5c1ba876c94e7378c1558e068edb1db4167875b0e851bde1c683931c3a391a204c5f10d3a1a6c03781630a7e15142a184a7050e01e402d843d08124cac5418e33109637c470082b50c32116c3bf87830fb61d6c3b386f707b202ec0b39354881310f42f8869d0d3601bc0b1853f0a8a150c253828700f2016c5398e331856301c0b380bb23ae1022603c645079e19342da8dbd180d29ce02d8a828be30a1c53985f1264949b60ae869b03624aa46d5831506e549269958df68be329cc037869d0d36058c29f8925265615142a184a7050e01e402d843d150638cc2f88e2b1bea484c1b982b51b620bcc18a81b1256235da2f8c28700b6058c34e869b00de150c253853f0a8a29cc5418e33087a01e41c983d30ec61d9c3f487db0ef61bc422d845508320fd42f880bb02ce2f222f8d32b0d360ad42f88d2311ba480e0748e50950710f434d860d0c22184c53dc58d150529ce1e78163050e01e402d892b1c6611145398a7b0d821d9c3ed86f1017606c48ae92771b5545769098e2c8d8311141e7869d0d3601bc2a184a700b61b041c683931c3a4a841ec4e1d8d3a3866042841294f70ae46f146c1888a1a7434d806f0a86129c02d86c107b529ce14383cf02c624ac71984450d3a1a6c037853f0a8a150c253807900b629cc2048a7b0b2e38646ed82b5242602ec0d88da094f7016c0b1869d0d3601bc2a184a70a7e151414383cf125638cc5398409088a191432685b500f229ec6034e19879e1a749508597010a104c6ea80330501301e222927f15070f648ae845a881311141e7869d0dda1bc43f487db0ef61d9c22a83d307b210541c68409254129ce14383cf02c624ac71984450c8a19342da869d0d3601bc29f85450a86129c03c805b07260f4c3b187670fd21f6c3bd86f108b611541fa8a7314f7059c05d82b9249129ce309869b181217b46d74163850e) (ReplayFast.packedGroup 6 0x1fa43bd86d502c6022434f8629111205840378b9f066a24925cfc69d0d3637f430c845b0a8a14fa143c0890d3e0ccc3148161079e058c03c805b0c9a191437485b5050e02ec0dc8e3313ea3802143c06f0d3a1a6c37887db0ece0a1c541c4a70a8527d630c8606866702249af81618112058c34e869f02c24cac228884b0c52222419981b91c6637c4224861907f338ac2e68cc68667058c044816126561144425869f0c5222240c3807900b602ec37686ef0de21fa43f587db0daa1c2c398876707f20ccc492c16300f2016c34e817117da000c0088071058609ca444c69d0d364cb47068beb17de1bde2f38bec87f31a7c314869d0d3637ac6fe86191992331c2f98de7089237d20b0c3cf0112058c0ae869d0c9a191434f84510c5216d42f883f9037238cc30386191c02375c0b08597089233042e68cd48c0f1a7434d8cc9198e17cc661416180b6375c6e081610b2e095c36343f9811211442f8807900de016c34d80bb07f21bc43ed87250c0e0dcc04b82f3259e3712303c08908a217c41fc826b00f2016c05d83cf0c8a19342da869f0c52058c37b86071bb637a4224833523ae4a846d746f7879e191432685b50d3a375c9968e0d0b2e2fa2303c07900b602ec37787eb0e161bb43f486d502c6057412d8e3d00e2165c0018e33268e05c22f8c6e91856025a1fcc69f0112031c0ae84510be209f41408209054e0a0c019807900b602ec37687e90daa1dec1fc86071a3249c46f446078d3a104420a842708ae18648ea45f1879e191432685b50d3e18a45ea8dfc87f3375c6e0917b1c190d76063828104fa07fc1419226869f4ab41588dd682c301bc34d837305e6031c6eb8dc104ae49820afc33514450226037834f00ca022421c815f07f2351c0b085f11c66110c1ae45f182c601bc34e83351c82221468e43f982be10e4220835d8d3a1a6c72389250a7d057e21c869d0d3610f421f843b058a14fc5bf89251c7d02261a7806f0112057c0dc915d24d9057e044834f260a02241a7932b02c6016c03c8e2d0dee37da044c34f00ca058c03c806f0d3a1a6c1ae8089037206dc936921301d635cc0678543098601fc04288851c5234ac715815f058102261ae834f265601e403786a10d3a1a6c044834b24260dcc179831507f237fc11785430a7e129c93b43f9811201bc34d835d02c601e402d869d07f21dcc11782b50a7e02ec2a286ed0fd231ac69a8c7081130d741a7806502c601e4037805b0d3a02244fa80bb0dda1bc43f487db0ef61c0430388891c6638a48c18d1d0be238aa444d32b00ca058c037869d0d36150c29f8c05124a0d7c19a8beb110a173468e8e3e86bf129c02d8df3098612cc6b58df901ea0544097408986ba0d3c995816300f201bc02d869d0d361dcc0c380bb0dde1fac3b880891be238cc200853f124a38aa044c6f10fb61d9c37787eb0e160d3c0b1807900de016c34e869b0a8614fc253892507a60d7c00980888ee701bc02d869d0d36150c29f84a70a8a2a0a3b6c41911750d761a7932b00de1a6c1ae834b24260dcc8f4926d05e60c543b68773045e01e402d8def056a02ec37887db0e0235c498f814d1b511dce2278e168edb0d741a7806f0d360dcc18a82f306de0dd41a5921324da058c03c805b0d3a1144117844907f20ad405d86ed0dde1bc43f487eb0fb61c4c3b887670e021db425385390a8a10046d88d77029a078a200c39308011db61e98013072604d46bb43f9869e47a46ab435d8eda0d740dc844d1c510d763b6834f265611440b1869d07f237c47148e3323060d7471543f9869e4cac228818700f2016c05d876d02c61a7434d869f07f21dcc19a8beb17de179c3128bec8ee711346f9476d88a20d3c0b1807900de016c44481b9036e38cc6b984491c560e4c6de87730fb61d9c3b64889869e4cac228818702c601e402d80bb0dde1fac3b888891c66112471583931b7922261a7932b08a2061c03c805b01761bcc3e187570de21f6c3b386ef0fd61cc438580c300ca058c444833502e2004c0088dc704e61634141922a911311241afc6f30f861d5c37887db0ece1bb43f4877b26564d841af8df48edb3844032830904960944017858d028a129c1ec46f7866a0acc05d86ef0fd61c2c398816f02e20044444434f80de0d3c3b686f6918b49a4495476d8872301a37bc6f7069e01bc60346f78dee0d3c063806f0d360dbc1be91d31a3a385a38ac06f0d360dbc1be92131b511bde1a7806f0d360dbc1be92130dee06c46d446f788a20d3c117806f0d360dbc1be8dd900de1a6c1a7837305e60dbc1be807900b60ae42cb86c104be388a360d25301750f5e15891d0869f0d3c1eb8e2c8be31a74041935b11890f5e1a7816300de1a7432886450d3617c421c83d70d8239048c19269064a1c5472992b505ee2e8c2fb8b9e8d83111472945f183720d3c0b1807900de016c2f883d70dd202ec37887db0ece1c0472986c11bca0d3c2f881b900f2016c037816307ae1ba405d86f10fb61d9c72986c10d3a1a6c2a184a7184e38c22f8c1630d3a1934322869b018e113422884490e3a395c6f18e470b6a165c6608be9198a17341a885e726e2308c66182d304f90d3e1a786f7087210f421f843b0be20b1237bc34f1bb6058c03c806f00b61a7434d86f70a8614fc2f884a70a8a1ba4719876d0d3a1934322869b079e))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec92a92ca8c0f032c063817b00d62454037869d0c0e08d40bf802f01f20a046948401049a1634224877301be10e4063805b01120d7c45fcd771ab601ec01d814916c51006063869d00de05fc017828101f203bc11a806b122a19443228325089210043b9c1bb1afe35dc3b6c5cd1ad5100669480df087201ac48a805b0ee61db403d80bb0de21f6c380840100b6165c6bf8d6111130bdc9644773879e191432685b501be10e4063805b0d3602247268de106be35dc6ad820500f61dca40fcdbb240234fa3b9c2f7029248cc5d3476d9bfa165c6ea460780d624546cd860726561db2303c06b1b360aec06f8439122a36142cb86070edb112496c460780d6016c994933b1b06345412b927c82f701ac03786a10d3a114444484510c0e01ac3b68773103e1a6c306806b00de01945bf8e512332364c07582d502f51dce3b887728edb1a8434e869f010201fc0428d1508661db46ca4715856e3752303c06b00de1a8434e86071b1e0204907817f004603e422887148c0f01ac03786a10d3a114430388899b2e1e06040920f02fe008c07c87158e2a033a303c45100d601bc350869d0f02181c5bf8d930102483c0bf8e5101f21c52303c69b0ee21144308858d0c0e0acc135806b122a016c350869d0d3e24ac8c1881f010201fc6c28d951b3210cc21d83f504be220445f83590e41207e228892b00ce01bc61447818ee211443b9477180d601bc06d80d301be36d469c92011b2d181e035806f0d421a74303932b1b0e0204907817f01f21144728871581d203ac0d646f787a61b1690b86d4866701ac037869d1b1e37c404083328c0f01ac037869b08a224ac30680671c6a361c0408d1c87f301ac037869d1b260ccc6f9435f80d601bc34e8d951bea0cce931817e858b37d49948dca8113016c03e86cb1bcd01ae04480dd01be381c035808901b61c520b1cddb1c661a7432686450b6a38a42cb8cc080d7022406f80d301ba058c34e8e071c5a392419a8a230112058c34e806b124105be02d8e42812f256c3c040898666022404b869d1ca6111422186c51c81057e21c935e811302240b182c502be0ccc117884b0be205bc1fc805b0d3a1934322869b1446299c53085f304de17342f38a5f250a460c2da435d80b6096c1ae416f82be0b1404b806f0d360dcc179836f06ea016c6fb808323e647b41408de3050607fc12d82ab244d057e04b8e2d02be05bc04b808902c60cd434d869d17de2fac34f86290dee394a0afc15f2656025c6fb416f812e0d7c03c805b058a02240af932b143202ec37787eb0e621c2c9248e2d012e02240b180790d3a0cd4442817102de0044079818104e60a0c14482851abe34e46e7935f00a6030c0504401a57637a21fdc27f05064a721afc1b91c59057e1af82c5012e058c34e8de302be38b21afc2c5012e378c6fb8e2d056e020c140827d037207fc1418888858b025c0448e06812f022404b8439087a10fc21d935f0589057e12d815e82c31a748e440978112058c34e869f066618a41af884b012e058430c8a6307f3096c6e2416182c20224199835f1096025c53c85f100f20574037805b1bae0fe405d926924850fe6037805b0d361bc43ed872507f237ac041828106e637040ff82f304ae08fa1fcc69d230638140b185cd18d50d7e044869f066618a40b0816300f201bc02d869d0d36181c46383fb2656061c1fc81b901761bc43ed8701080218645f6833506be150a200c33307f64cac0c3807900b6058c0b080890d3e18a430383f9037202ec37787eb0e621c2c37687e90daa057449243fb918e181c044869f066618a40b0816300de1a7434d881f07f606e40db840087f70ccc374860701121a7c314816102c601e402d83fb1c66376c1fc861913ea096c041858d253a17e414192dc87f70ccc374807900b602ec37887db0e021bb43f487390c0e022434f862902c2058c34e869b07f618646648bed06a20b3c12d8de487f729ec04183330dd201e402d80bb0dda1fa436a81610c0e0b146f4825b00e201e402d80bb0dde1fac3b8870b02c600dc0038003000a00e41fd816d111234fc20a8181050602a253dc3330dd201e402d80bb0de21f6c38086ef0fd61dc4398870b0d3a058c0b080890d3e18a4303881f2306231c037869b0a86379460293710986129c6138db6918f181c044869f066618a40b08163118e4cac53d83f98d3a38cc7148df10c32460c1fc4a7ba656022434f83330c5205840b1844d14f524966fe9347124929ee34e8e451be6186419a8bec918f181c044869f066618a40b08163089a207a444c07900b602ec37887db0e4a058c12d91e3047e0bcc4ad481f8c9a191472285b513e9181e044869f066618a40b0816300f2016c7008e031c1a22240dc82bb010647cc05d8dd70de21f6c380844d00de1a7434d85430986129c2598e08880348bc6b9433381124b42143c4510c19058604481630d3a1934322869b0d3e0f3c199862902c2212c04b85b513ea181c6eb8597250e33020b0c0890d3e0ccc314816102c601bc02d869d0d360a1c9958889080206e471985430a7e18644fa84a70a8a29ea200c333050e4cac0c3816301121a7c314888902c201e402d869d01761bb437787e90fd61dec3b88b9f1c6637c430c8401118e115c40f8e2a973f0ccc143932b030e01e402d80bb0dde1fac398870b0dda) (ReplayFast.packedGroup 6 0x4a9436b87eb0dc60fe40d98dab1c5a4804695841901190fe60bd81611c0201ac97c8d8f0d3a0204037817f01f2354c0a48703254a1b543f486fd0dda0aac03e80ef00b61a6c160c0bb025e10e4541416182f601ac037805b0d3a1a6c16080852306058499582f906b20fe405580b70892150c70e840f124a129c1c68415046a36246c98d9b07a6365c3b1915b07f50fe634e9183010a01ac03783f907e6364a1fcc69d010a01bc1f983f887f7186422b43f980d601bc02d869d0d3636249238d9b01ba111405d86f10fb61d9c2248e1d071a36fa1acc44b26bd058634e82c1230605ec035806f00b61a6c0b080ab016e11242a18e1d124a129c1c68397046a36446c48d931b0a00fc12d86f700e105860bd93630d3a0b048c1808507de01ac037835902c2364c6ef80dd046a05fc12d80f914310d660bd82c10d3a0214037835907e705fc018916a86b34d8c17a83ef00d6016c6cd8d891b0a4a6422280dd04b638f4363800d04810bd634e918300d601bc02d844b0d7638740188397238636446c48d931b0a491c01f80dd04b601c436a87e90dda02ec21e8d96858301ac48a83f905ea4cac38e82350ee60fe417a932b0e3a1a74040806f02fe03e4077802f02f61c0c11a8d290582016c1ac8d771ab637d40a4807b07e602ec21c8e4f1c8d0fce03283db80b627d21acc3f905ea4cac38e869d010201bc0bf80f901de00bc0bd8703046a01ac48a84011a52016c03e835907f602ea1acc06b122a4cac3b6806500b61bc43ed870106b2173461892ca86b31bb43f486d500b6358401d814900da099c72c42f585820fe40bd806f0d421a7434d869f0dd20bd4040823502fe03e41ac81bb036a35b46bf8d751aee35942268543240212cc3148d79086634446bd861908324c4449f435982f60fe416086e905ea1a74040806f02fe03e4381823506b2288c0b0435987f21ba40bd82c105ea020411a87030d3a01bc0bf802f01de03e41f986510c8a0c941ac83db07f7110c61943dba5c20a0c03e869d010201bc0bf80f901de483c0c08703046a016c05d86ed0de21fa43ed86e10daa1c0449083db07f64dbc6b48d4901160524690806d052647fa1fdc07d00b602ec37887db0e4a1bb43f487390dc20a0c035891504b60b2c8f185e512b617e412283f5000a080417b808f1ace0a4c68843db80b635b46a688891bad0d6634e808100de05fc07c80ef0062008c11a83db08c90bd6035806f1b361c746c48d951b26361403e844305ea06ec9348d6285eb096c06e808300d6245402d80bb0dda1bc43f487db0daa1ce439282f51ac60bdc360823f0bca07fc1fd42f584b60374041806b05ea00bc13f8283059618646cb42f580de019c02d813d05e608fc002807085830fe40bd806b122a0d64995871d046a1c0c20087730e3a1a74040806f02fe03e411a8d29079e48dc02d82c1117e37d2160c69d010201bc0bf80ef046a34a41e7806b122a016c322869b0c9e01f43b680bb0de21f6c38082c10a8614fc25384c50aa636e409742c19a52016c03e80bb0dda1fa438986d500d6245411a876d0d3a0204037817f01f2483c0c085ef05ea0b042e691b1103e0dec0ee476d8eda35fa200ce051bd617347064359879e0fe40bd86e906b208d44638925080217ba463c17b07f21ba41ac869d010201bc0bf80f901de00bc3288645046a0c9438183cf0d36193c1f98543123214fa1f9c281118d0d661e786450c9a16d491b806b0d361a7c6cd871d1b1236546c2859707e618a46cb8daf0c320d6466d43f380fa01ac6c480dd07e528666ba8a191ab1288e6f08d771ab6096c50cc2f7029247ea492c06f0d3a191434d864f037606d46b285430a7e154c262470380de036c06e925f1a490fe6228817b26bd0be69b98a191bd50bd63b8805b1a9624946b5417b80d62454037869d02f60bd46c78e33010205fc01882f90b9a0cce8b58e2a85f30ccc17ac17b00de1a8434e869f07f20bd499587810e3a0214207841323b2394217ac3f900d601bc34e82f505f202148c184131b2600c40bf42f985ea05ec1fc806f0f020be2232c05b1afe37f46f48e4503760bdc10289210e061f0c39382470b1a0f9a1edc69d010201bc0bf80f901de08d4035891500b601f422185cd1baa352c6b5814905ee04b438187c30de602ec06d80d31b46480469142f980d601bc6c9871d00ce020c68e42f582f61ba41fc806b00de016c34e869b0a86129c51183ef010a103c2098415006600c41c68397238636446cd8d85253200fc22283db0ec61d943b587e90fd61e7c3af86bf0e520ecc1d8828100d624542ad805b248e361c102926b259e005c12f825705f20bd4232929294470fe434e869b00de150c253853f079e05ec37486510c8a193c5118235064a246626285531b721a6c48c893d06ae2472511c3cf246e01ac02d8d9b1b0a365438e859707264ca41ed8d830ed6080412b879f0e5209023c0c6a10d3a1e0238ec06b1c490fe61fc85ee8c0f35ac9258da28bdf031c035891500de1a7438e84491b2e391c0bf85cd005e17ba1fcc60707f127d612586f105e628ea492c03b1a810fe606580c700d624540378ba11a3a11241fc85cd1c7d231e21c806b122a016c463807b01761bc43ed8701124217346f08d771112356a490c05b1afe35844448de8918f10e4063805b06be37546b5807d05ee)) (q (ReplayFast.packedGroup 6 0x58c066869b0c1a031403586a10ca2191434f8333064a01bc994933b04fa10cc16981c3035209b467982f71aca35f46888d6706ba061412c834d12cd09b604b835902ca09b2037c6510c8a0ccc192816300f201ac03780ab066a33cc0e1806b07b60bdc67443db840a017c066869b0c2216340d7869d16ea2dbc12383f70e521e7c37a835f816602ea1aecd651af234440c28419135d0d6634e8b7516de0fd45b5434f866a4a5217ac06b19ea0cd417a4333839a058e0b1822f80d633aa0b1c16302df01ac67e416380f205bc0b1808304fa0a0c99d9329037201ac681806b1a16110c679805f045d09b634d89a9133a0d444cf416f80d633ac0b1826d089e01ac0b78cfc84db020c14080250d3638d4306416f80f205bc0b1808304fa0a0c99d932924de4da41364271802e30bc372426d80d6340c117c06b19e634146788ce5056e010c20c80d92502023a0b1c64d0c8a08bc0b7826d037206dc7158ddb1be238cc6b992690b9a16d471481630b2e059c5ff416f84e2363c0dd816f1ac509c60dc81b702de35ca117c06b045e09c413680ab069e33f43288645064a01bc34e869b066a0ccc6f08d771c9a017c10280f505ee2de45ba85f3048e11342a18729094e1e7c382813486670cd4328864506650d3e0358cfd0c8a09c432685b5015609b4328822f064a0cd41a78de11aee393495082f716e50d3e055827104da0cd43288645045e0cce19282f580d633cc67492c31a1509c60358ceb0ca2191411783250d421a7434d869f01560bd4033844f1a3a14fc2a1807f096610cc2aa82711c5638b42048d2a84e31a7434d833510e2226c442889311020d4c1fa914310f508be055816f045e09b66fd8692845f01ac326864519e633f46818d0b066a173493485b5268a34020bdc06b1a0505be22888c482c3391c0718db0816701ac67780e31a0902ae0358cf480df01bc15982b11bb501be38a8df080d71a6c037816104da01ac1b98315015602cc90992a908921e02059c0ab00d60d3c0b040ab80d60584059884b00de02ac0408065241e1a6c1b78373060a17ba059c0ab02c201ac037869b06e60c5499592130f020d6413840ab82c201ac037869b06e60c54995826d25521c7490992d080d701bc34e80b3010a0fcc059808502f609b405580b502c201ac037869d0d3636146c4816f1b0e0dbc1b9828106ea0bcc019835d082505be0bd806b1b12361412d869d0166460c6c983ef04da02dc05580b502c2016c0b7822f25321b1c935416f84da02ac05a816100de1a6c225836f06e618341ba82f30c2605ba059c06f0d3a02cc040817f005e0a0434e80b3010201bc0bf801b005e08d40bd816100d62454199822f08020d64900921d237608ac47d435984da01ac48a923f0b9a4a9a199c17b25a102ce0bd826d015602d40b0806b00de016c34d8d851b12096c059808323da0a04141836f06e607fc8ed40b384b601ac6ca826d015602d40b0806f0d361c746c3836f06e60dd4179816f0166184c394860d0c121e7c227858d0ed6365c6f38d9285eb1144495426d82c209b43b882f506660d3e1ac884a86670584136877105ea01bc34d8373062a0bcc1b783752656021434e92130666483c0bf83db0f020604077844b0c0e0ad4117433380de05843b8834f05eb09b4042806f0d3a05ec17a817f0062104c21c844b0be20fe217ac26d02f61a748c1816100d6016c32686451b0a364c6c4825b05560bd411785b5088a165c390883725a509b63b88161066601bc34d8373062a0c141b7932b00ca0d7c1368081241e119442585ef871607ac8b344658d3a09b4040806f02fe03bc907818102c21a6c1b982f306de0dd490987810c0e0ad4138c451045d09b60b0806f0d360dbc03589150e3a361c154827104da3624228860d1a8a0b4c422435f82c20ccc037869b06e60c141b7806500b61a742328081241e05fc8de80ef07b60e2c0f580cf087217bc05d807b00fa0d7a2f7c16100de1a6c1b9830505e6016c37887db0e0217bc6a8812c8bdf0584037869b06e60c1403592f487b71a74040806f02fe03bc017920f0302058434d8373062a0bcc1b783752656019402d92130f0236e430380c3087201ec90880bb07b63592232c161066601bc1a7c69b06e60c140358d8c86670584328864506660d3c11a870326324c041be8320869f037406d816100d6477c6c0433382c201bc34e86510c8a1a6c199836f06e60dd41798465010208d4907817f25460c840c0802f01de0df4140834f0c0d11960b0806f0d360dbc0358d8505564bb46c4433380de1a74199808102fe00bc140846502f60584035891500b61a6c2f7822f0802111422192b50bea17a42fb8a7f04b628c413792848bdf119421c817b26bd119619983f98d3a0204037817f01de00bc9078181046a058402d869b06de0dcc951828106ea0bcc6dc860700f602ec37686f10fd21f6c389870103ba04b46b2433382f601ac6c48d951b0a0ccc21d8d968667096c0358d9500fa0584037805b0d3602ec96986f11b0e1f6c392929b06e505ee0b0806b00de1944322869b06de0dcc1be92f306410586035806f0d3a05846c7808102fe00c4199806b02c205ec48a83f91bb64cac6f885cd25a238ca207c05b07b602ea1fcc07d00d6058497c8d8f0d3a0204037817f01f2354c0a4920f030205ec38192db1c02) (q (ReplayFast.packedGroup 6 0x7721aac54708b10cce2ed86a8865f039c03f80a30142453c0fa42f980c606fc09e42c18bbe0a82139c273030a060c79a42739ece06247e440e180f606e419a80e102d505fe2a981f682c3019c1f640e181c209e20afc53f0a8211d428240e1a3ea1c3a05dc79f0eb102ce86682f7206101be19880470d360df491040478662011c037806b0166340c67e807d037a483c0c98181240208d40358cf719d24b1c6728ce7055a01740dd80410176022c37187eb0dde09cc68240bb80d60a0c14492e119e902ce0358cfd00d6340c02380b326560be41c4806f046a01ac67b923519d233bc0dd837b0176339c0788147039201ac11a8ce900ba01f434e869b241e06040ee87170e321f6c3e187010de60b0205dc06b19ea33dc34f92d519ca0a8c144832f155902ce03782350ca21914192804707120ca204bc0f1028e04b2023c09700ca01bc11a80810d3a19443228047037a05fc017824b063e0e0c987404782de025c037806b1a060384685806b265633d422182b3046a33a402e8cef036a01f403280b301761bbc3f586bf00d608d4674805d00fa020434e81c91a3a05fc9328d0101de03e4678839319ce080c023801681c301ac67781b500fa4cac03280810d3a1a6c070815f0b1a184412680cd005e05fa04bc06f02c208d43288645064a01ac67e81bd240205743a88235012e0cc60358cfa812f0e0c04b806b0d421a7c6798d0319d20bdc1fa8433066105860b7806f046a1944322832502c10cc61988b7c852708848a9416182ba1d4411a808100d633cc6818cef19d20adc0da82f702c2342c2e68cf50502058e0178d4282c301f402f806b1a0a02cc21d80bb0de21f6c3928161048e07fc102828119e90586035869b0b1a18442278d090b2a3402037c22f02de0584037932b25a201ac67b8d030d3e342c314829282c30584199833500d6340c035924f1a1505860358d0300de05840b18332869f06fc0674163866a03840b1806b1a020d3c1c980e100d6340403082b301d64cac923869b06aa0b64948828319e2080c98e87330fb61d9c1ea858d25ad0d56035838319f50d3e0358d0501d61a8434f8ce50866106444081c308a23942199c06f030f4cac055416182de05ec0b0806f2656491c0dc932b030e01ac6858cf50886173419a888f184a1fac377835e82c301ac67e806f0d361144308858d0c1a184c070932b248e1a740dc83331bea391c0b08e3f0566018421e80bb0dda1bc43f487db0ef61d9c22d92bd07b10cce0dc806f0d361144308858d01c24cac923815e82c711049b3415f80d633d40598d051a020acc21d8061072649d2070c44f16fd01be117816f00d6340c0358cf300f206e4037936302be038434f862907b6110c0b182f50666017c221869b00d6194432292451a0a02ec30c86f10fb61d9c1a7832519d20bdc5bb835117550d3e035805f0886070c9348d010726499a198c69b06b20d445cd416380de057c07081c30662058c34f862905260f6a198d363037201e41ba83db08860cc417a8333810601ac67992451a0a017c05d861924a21bb414187e904fe1ce410492c5059d0cc61ed869f0c520bd4149c06b19ea341419a85cd25e109f622685b481c305ec19980c500de0e240af86510c8a0734192834f04fa0d7414980e11b4236946b28d9f05ee095450883f881c30a0c3288645064a025c9b181b900f21a6c1aa837b01c24bbc1fb83f3080235a402e921f0bce0cc45dc4401a5de1a6c02f921f23c6179c12a8b8305ee359a1f9cde91ba6017c12a91e286ab194432283251bae4d4c1bc83f8869f1944322832507124d8c1f983551b42368c6dd8d6505ee0d3a1aac097037201e41bd80e125de0fdc3b6805d01761bcc3e1875706aa17346ea82f707f10d560dc8de91bfa0bdc1aa43f388024cb49a6433380d6340c037815f06660bd41f9841380d633ba1fcc33116cd0fce0358cf307b606e403c805f06f6020c035827d050649421edc06b1a150d76041869f243209f2199c06f0712057c0b1806b1a1633d467785cd066a382a0b1d3630ca2191434d84011bae37ac9968e0d111e30245da8353184a2ea43f583250e4649a49678e0282bf058c0e1815e82c71a7c0378163010609f41408209054e057c073802522cd057e0378163010609f4140820905064d8c0dc807900d6057c67b806b19e633bc91a92c500be0dec8f1416382c6070c0b1806f0ca219141c481cd064a02ac19a806b19e633dc6778ce906f60bdc5b3416380d6058c68142f580d633da162c6f30175058e037816284e710ec9574163a6c606e403c806b19e6341467a8cf700be039421d8335040a02ec37786f30fd61f0c38587310eae09cc1418289050a3394678807f009e058c92080e719ce0284079818102d5058e0dc806b0d421a7434d8cef06f6114429f854306aa155417b84b519d101be117806b19fa01ac681806f0dd2058c35086510c8a0ccc19281c3058a4ca499d81a900f201ac34e8cf319d2342c6778cf119ca017c17b84430086061406a89a725060fd44d242c58ca21914199832500de0bd2136c05f26a101be03c8163035e033406286510c8a1a6c308860d0b1a01bc6f08e4b00be0adc0e683251aee03d417b826d066a081412387290e4a070c3cf87db1b621c143888755025a05ac0ea835484db37d4162827d04b20b4c5088a1280df) (ReplayFast.packedGroup 6 0x341e101828b261134162b28d038d061962680c0c30d6e183267fc4450b220f5267ec619059d33ee0e280ff028933de22683ea9847111c6114cf58366495c0994cf3838e0daa38ec71d0ff21e6c38a85e70b9e18bc3564cf1853633be07480a499d70a8415181a1032a1f3c11780ab066a05ba674c3572369339e28c809f03592c4e58983451585339658383451571336e2ac857499ab11842648488998b152c660c71f0ff131c63c487f49867143c3544c318a1e1272617c6790d29048e07c8176823b048c00d811c9857179c3574c298cb646ac613c6450d513096237849c98470e741f34c098ae61ce43de43cd8baa18b21e1c3c3003e0f32603c64d0d5130160288427072e0f125ffd1ab0c8e16125f7c50908de127a5f5c7870f5615cc31a848697d319743544bd588de128a5dcc46d09410e6632985850b06015c1cc83c4976b11b424f4bab877616225d4c56300692e9e23191a50f311df637a877c97471f7c3464ba1822e128a5cfc5630ac200d20f6c4d5090e0ea421b41e783da079c067488b85a60e22432c8650672222a5cdc2d30c512e0e104827e97031f843de4b7f80fa110c394463f80fe18fa5bec01b04552de628c9197019e01fc0d44b67872a0f925b1c05101450d8619a836083fb28a470c839703f92ab6029823095070e4c53fc3d50d8b1b140384a7b889a06f425d817909fe07b429d4a79a47a1b82533c65d0461298e01f80dd04ce01c21adc2ad06f64bec05d835a94c3144c0d64a5f807e0f5451dc6c51bb9288e2ef843482f313fc0bc4a198cfa1ae2509c8c505b528460e2813c93eb03e40de819302ed1ece06c8045083a023a2d1c28504061eca2cec59d0b4619624f9c5690cb126a628a89a78cbe1aa24d2c9a50292055c82149a59f3a0544800499f80fe06aa1d0c5170d510e7e1d0839f0cb1267603d82b32429259e4f98240816702cc886495b8f3a0f1249fc46d093924ae3ab879909e5249610082bf124327cc11f491980a6460248ac1cd027923ee1be836a918f072c1be830706d51f46158820500f6017c93d92cd0fa10d3e031834e918b175c35448bf866a06e40b5488f85be22262ec82a49097073c8b34837871e0f4a40fc05707890c66228881e86230c641888658903f1adc30747a585161e923f8c515093d1fb61ca83c48fd700cc1e347e98e5205a436a933d00e21f8e00383d28fb7196c35447d98556164c30b917d04811f5e1ca81608fab0bcc95947d1847e0bcc1b547cf853a1aa23e2c5150d5108ce10682328f874afc03847818d6e0dba399c7810e651efe17983288f730e3c1ea47b786fe0ca23dac44f019d1ece154925904e91ebe966877e86e31adc1b847958f2a13ca3d6c0f503621b943738c2d0dee04b40ee82f306ea0daa3d3c39507911e96021820301164c0c13a479f83421aa23cec39b07321962376c06d23f21bb2070c18901c11e4e38f854880ef0aac12a80768f17047c3c1c517035101de06b8043051a01da3c0d2cd07ad1d4e0a686ec865f01340ce832e86474a343a940e181e6038218dc31b0c960c8a207c065081d0d5602d835480ef01dc92d45f980be17e2044c44101111b1e03086c68ef306cc91d40e1856603823bbc07b26391dce15b8c268df303cc37c477180ee4c8a3b7c067237d1db6029917e812f06cc04b476783664b923b1c1b326e91d8621e8dc68ebb01dc8e5475b80a608aa3acc69d22d901c602d807080db016c036407380b601ca0b5c07902d508fe02f823e811f01dc047427580f609d20b6c07902d905c603c817087ab01841ea408b80ee022a1fec07d07f90f4e03083d287b301841ec424780be091a120c05f0481091602f8244826b017409a412f80ba04ba098c05d026104ce02e8132825b017409643ff80fa0ffa046c077011909e603d827884ef01ec13b47578fc61f523aac7e30f691d3e3f187928e971f8c3a747398fc61eb2398c7ed0eed1bee3ed86fa8e531fa45c047258fd21dba390c75d0e951c263ae87088e3f1e9c3d2471d8f4e1e7238cc7a70f151c5e3d387788e2b1f3c3df47138f9e1eda387c7cf0f5d1b263f886c88e171fc43d947038eb61e0a380c79f0f891bf63cf87b88def1f0c38c46bf8fd61afa37ac7eb0ec11bce3f5871e8c771f6431d46f18fae18ea364c7d10c75005e36480168d7f1afc00b46ef866a06e4159835a87af017c1eb46ed81ea017490242138cee084a374c69b236d1b8e02991848817021420540a980fe02a2052c07f0149161632e85848d8301948a4424b80ca092a206c085081910460428410849f0194127424d80ca0932128c06504a109ee041827a84ff020c13f46b98d361ae224fc65f093d141634e850487cf019c1f3413d80c604f20a1c063028505160318144814701fc05140a180fe0282053c07f014d05060318140827f018c09f45838cba160a2c5c65d0b15161e32e85868b1319742c444a58cbe1292250c65f0941127632f849c8947197c25146958cb61a5234bc65b0d2d05e6040817882ef02040bb417d810205f21f4c06707d10fae03383ea87cb019c1f2469387de01ba140c0830501181e03592b68bef19d48d545f5873a45ba129c06504a517be0358d068a8f01ac682446580d6340222cc06b19fd10060358cf287f301ac67843f780d633a21f9c06b19cd0fb60358ce486bf01ac68443598e2e)))) (q (q (ReplayFast.packedGroup 6 0x1b5411e87289c830b8c7204e538952405252fc38f14bd393e8488261218d393612a82571de9392e1a583249c93406c764814d20d9391e12d81571fa1391674a814b1cfd390e813814d20e539062ac8cdb0cde47c271fc677235538d633991aa9c673bec0a78e969c63051c74b4e2f9c5e05340a98f989c5f3f040a4900e826b091c8fe8134892f125c35447f98f261fe2716c2551ded38ae2ca8e7a9c533ac412e8eb2900f097c13390709007200c19c88069c4b14343544e239fda39fc12f8fde9c2f19cc34a4e1184b6095c8504e0d8abe16c23e2c5d70f89382e36d876907a6001c6ee46c78d8e0902704c6530cae0862703c50d0359381615c82409c07047c08c8e018a2e12723e1c7c30efd37fe8b883e69bfb113c1f34dfba0ee096c83a4df9819a030c0fd4b7f8cfe1ae227fc4ff23811c46108824a8dcf0cd414486e702d6000c0088b7e8dcf1c4491687370dce1ddc002808a96ff0aa45bf4df7836e03d409a4df5874a19626f9c50122b137c615882469bdf01541e341238332048a6f5c1bb026937a60d48a61169303e48e049df8e2a1e6a475cb491bd223ac08789de9bd3042c0888942969324444c9810d1691379e031813f0052033a6f2c46d1bc71a1432c4de18c6e0bc26efc55b0ae518ce2e186330e1e15d431786370d1646bc17846338e8e1f9417886330d15376e0e08d308e3b1c7431a8631103b173c40e86ac8e3b1c742794dd98cc21a226dac6a7181306a40d3804d014923862f388d38ab630242e748798bca15742e748778bbe027c151483d857a187a059c0b30056092c4228d7d1026238443b883d10f2234a470c0b3108a35f440988e11072031c41d860b0bca4482470c0b3108a35f440980c7010a020c47090f32236182c46885cd2241238605988451afa204c063860b0056092c43c88e12241238e39c87ca91c3179443a487984764342415c8d50b7e20fa059c8451afa22cc05988310b7e22c2059c87f108a35f44098d69018e03146da86750cf60dcc059882b10f2238c1ab88e111b520ae06385c9105621041ab883b11c318342f39112816700ac12580c7010a020c43b88e101660d5c87788d90c1a17348894db590fe21146be8db510fe37642e48339104d37664098db78d2a35aa6d5c10905e1259e4b38070908b36dc6d588449baf205c44246e98cf61ba26eac1090911374e6e98f4b082e3d1a6e9c419083640f26e7c6750d29372e015824a9b8f0bac32c4dc5818e031433985409b6f0cec6db4d978a22365a31dc63b1b831c642434dbf80fe00a400c8081023e06aa6dec5d50d5136ee28c84329b733f047d681851e59204e409832a9b2f175c6cb4db78672210a6dac33910d536c603f808305460a7c2ee8d769afb01fc04182d31af936be35382a290a301fc04088509b570d144294da98a1e13745da4da59f7206147924da39b46087411188329b47209c10f88629b2f021403f84329b23087c6c7c55b0ae935ee0418d7b1b1e06140c48fbc9b1f35ec03f80831e52060c7af4ceb8b921a2a428c51303de06a2409cd69010a01fc00c80830056196c12588130f160e0c1bf81ef008e21446c88853104e33ac11588431b1e087c431886904de365c35485190a1a216c42f83f51eea0a348734d9790c2020c2ed85d510b621ac22982c321d1363e0418d9699d70dfc1c180831b1e33aa6c8c0850f160dfc02383830cb6364428b86a9068a363c19c88449b1f00640158d8f1b4317741184d979b2e368419a908f1d86096c8514da1a136405c17b90889b3f17142ba4d9180fe00a400c80830102047c0d586a705460ce41a288449ac30fd4279485190a221c240bc085010214246c8480b902e3584402811110153586086810b10b9205e3fe880f021e205a409cd611aea204a6b0c33d1ac135ae6b588989b33156c13783f50ba51c86390878c8f1701fc014801901021e2c0d24d9780fe020c0408f4d20b60a2482e4d9188de14126c7c07f0106020414f82a50706363635381a89b130064015822a9b07171441f4d81824a0bf26bfc07f010241347d4818d1e9d299e53382a49afb17641514d7b80fe020c0408f51209e06347d54a8388822a0a6bcc2a51aef006401582309abf357c6adcd5b1f8606247b146cd8d9a1fd26afcd5f20a535d619c880e9ae7021404084750a0935c601c8ddd26421d72428c33910a135b619b88a09ad70ce44374d698052031409e4d6790f60cfc4294d658eae1fd26b1c0bd05b535861a388529abf3ebc0c68f549ab7060c0c28f2e9ab306247b44d57841e09326a9c2650ae229126a8d1f90259085610a82170cb1353603d82a925f5352e103824c9a93154c2a04d478b2e0f626a2c1c702ed350e33486ae9a8303ac0e080ce9a7f03ac69cc1c3019d34d62e185791a5745443454d298832105c7984d258c3e348e36787e4947728ec1e949a5934a348c0a48157209217348164d239a4605447ca85cd1f45348e7f385cd200d348679c81511e3d347698182768d2f0ca434b4d1981ce3cda362c43d0d8a0f623dfc37f0f7d168e2e685a29a2b10640464b7f85122dfa685c0f30292342a688c053023d2dfe045930326111e962d3824e82cf0ac42e687a48013110c2e682b501b2106404686e10e5e1c941fe83ff001200545bf816704f1211e423833f1085342e0db816b269e04ba684c0570069) (q (ReplayFast.packedGroup 6 0x14648d95141a2821a22931c10f09112b2619f8ac8a4c3015c1e44ba38be619a43564b1b85c61f4c5d14ae5875a2faa564c34515912a7e1a08a9e95572c6c1a08a9292132aac572812b121127ee11089fa962f0d0458b525f8e161f7292ec4c71c692ea62c58585077e2ea292dc68306411e3608788e88e130d04545415b8f1a1c240ad4977868a25da4c2c973068226124c5d25b131542262f186289beb0e8c6fa43a58066007c1d243438686422292dc34512f52b1e19f8345158d42261a48a88874b0e941cb9088a4b30f142c45257809e028a92ac2bd0541494e1ce8447081949462318f68a2831f7c3cb91409b8b3714927c3472669492619e8986a48f02148a2849d093e0e5c08a8034a403170c59949c3938648028d2c085006a04648d24c7398e6136c49a47a38a961e8c344523fa47e37a25d0c515077a2e82922c69d0fb5490e07c8118a47f0cfc19c8baca4770ce45e44bb786722eda91bc02f050148ce0f78d9a83db13540f6868ea45f0b8c17846d1821e1b42915c32d1b85489e28c87daa44300c400f811e83db14643ef878703d9486628887da9ed315743318f68a42b1c643d84b818cf616d210bc2170412161243cc663170221e23f0c7e10fe9484626a8c78a41f18e424449c3868e0cfc4e152058b86187a900c99b06862c828ffc44b0c1947d63ef868aa3e71f7c34751db8abe476a5d3cba723b147c63dd87c90c3947a633485ed0d59477e2ad8d9e90cb219430f82550b35476e33a85aa9913179c2f98c889ce3135c73851d988c613ca8ebc4790cb147565f587dea3a7156c149c5c70525474600f8230a397112c3144baf85a20a9a4ddc9bb06720cfc5d749bb96060cdc58c47ef8fde1a324cbc9bb132d450e8a18c8ea39308a42c447e18fc22c728dfc7570f79350e2f68d42a36f06f40f951b5837a033a8d8c7df0d1146be4d58dfa98231324608505586560e1a4cccb0f067a26627aac4d509923182738c4c91261382e70589b7868e0ce44db4e0b960e0cf44c849b19c160ce41a389b09c17262c19e8b0293770d1c4dd49ab867e0d1c19c89aa93272c2419e89929bf737ec586c343066e260a4cbcb0d067a265a6fdc985067a2bf26f4cb151bcb0cdc57f491789aa135c48b4dc5930e0cf457f4d9b8a2637a2373c2ad0dcd33a63368ce8933b06e44ce435581be0d52533c6a314cd365606f8e0a865f1a7c1974807900e37ea67ec0e519f91b1606f86c486c30acc1b047d984ba1f62044c0df0111364e02f90548e3b179c38e4d878cbe37926a3c4451a8d35260e18d488eef0acc3bb46f982a61be23b8c0390ee125c60e4897081ab010406a4d858a323d52508c6771b8921962db8cda86e3073c1b847d581fe284204bc05d012d1d76069875c8d7701e434e807d1b2a460c6c9807b1b0e4cac6c286bb1b361934322886481971a740be8031241a033470c81c7008d009e0128281004603248e1924700c60fdc11780f500ce1194013869d019638640bd84411ce2019420082ab0d36150c25381b7008e4a8c91a87d506e513fe0e484fe82f307240bc51a5872e128a8c2c5970d8d21962cb85b510c9460622684b316cd45fe2298548a2fb1a548d585ad0b560c1422684b316ce47342c34d9f8442367a8bdc649235545be2f18b7f86ca2dfa8b5c02f003608c28aec207049d003e394800f07a52e065c0868ca2b719542d85159829a16ca8a9c0dd0d8d29fe1c1877c8d8f29fc363505988a2073c35b853e9be308146f84f5b80a604826accf5b1ab241628a7c50f093d45268a18c8d0bca324a8a1c5ed0bce321a889c6830abe16aa886d10d0b7a1724523510d949a16fc64550ef9906172452244ff820a13fa82dc201056e08fa727c567006925f6727825b20b525c622485010a7d25864b0897112e608844be4971843a087c4c9496192c225c411189629eeb0b642ec82de8efb03ac0f981fb05b20b7c3b2c5131ee91d2e07b830302791abe2f686af0fea1d2c3aa82fb0c6e166a37ac0510141115620e804501b210f41c7877d106e1d9493986f50efe0ec426b84548efb107402280d9099a13441d8877d08a932be26684d109a632ba7b4cf690d1538162cb8e04a1d314640d650e78a2a128a866c5db21371974848c51122f1423e1be862c8da71b4c35650898456162283bc2f319e541ce23f86589eb706340c18f5a84e30e4c138507186820b2a82dc257214903560c680d4a0ab01ec10286be81ab035404650538d0a0c92827c5111189412632984a2a08713bc276903d8a2a11b4251503180ce019434085b0a02b0bdc3b150078baa40062af85829fdb1f943474fc986621aa27d6c35f0d513eae10285f89f470ac4944492584ae24927cec7ef16393dd62ec86a89e2f4b341204f0386d63c0a738ce7105e91b0e36180aa9ce3032c0138e1d00dd225e78b841b1ce121b64368339112d3da636487dc9ecf157c2c24f658ca6191c2624e2d9c5a3b722d9c2b726d516be2d986470b5d3d5e7ab905503123d927abc18d03063d5a7b1d23d02593d7e33086ac99eb0bdc15b8cf49eab177c04f8436900320043474ea38a121aa272fcf551cbe06247514f55831a060c72e4a7f802a001453f4f51882a0f2a7a7c5d50b053d2e2ac85729e8f0b4c1c5487d867221f277bc5dd22f1396633c83270d29395e2ee86a8857f043c246423d857e) (ReplayFast.packedGroup 6 0x17c2361d1ed0d852b8e322864f1a5e17bc5718ca887e73014023920702c6461c04f827f0d850e4691f83750baa184c32e804f26660fcc28981ef26f2423c20983310156401c1c8807b033208bc0d88d11005e03dc11583f705060b4c02e82f507120aa491a86bd243e10e430843f3809e48fc2ea83f3211e14641e280330e7608aa847cc050baa19743548331211e011a1f9c5d50cba401c1f981a30d52193c32284ef1a2217bc01880f71952364e3b784c487e7401c91f85d5072214641f9873b85a618b21f9c5d527590e46999804f06ea1754309865d0d521a7422c833101560fcc024933904560a0c04f82d317360bd4023817b05522be41bf83910802069c91a9207059a03bc6c9873aa6730fcc1ba8181040e10041588163034e08bc1bf832b02de0bcc99c53b79c3a011a9d6c04f27594ed6190831d039604fa9d9c46d09d94ec632786a8a6c703049b153af85664ce619a9338a66f03cc45f933706c1442e32e8e248ec7421c78d910b208e1d8c87153ad814a4e6e074939a82eb14340ba4e258d3a38920bac47d02ea4eae96e8504a56342248a34ff7a39628a2784cf091fed3bbe34190d50cb138467778ec11c224232956d2b125592f765a3833917b94ea619093a7820619629d2c0c106dd4e6e9ba8628a3af1a148eb50d585ce435255cc33915714dd60618610a20f4dd458c4eefa7363bba86ac2e900693c2e8838f0b04b643528dcd1b9008d4e8e58c8ac9959224bc26d8c4aa70f4404892833520d11b4e33086d29f930cb47e452a3a70e4a8a9d0c3c50ac2161258ccb1918a94e7e0ba8504a73b072c1b7539b84c2095476953998d0a11e41748658a72f145c8a28035022a127a518c33914614e565e6930386722cd2829d0590a7e14e40e69052a18713545b65039983e303c26a8c149e1340e40a48f089ce339c49814eefa1863844777539385d61e729c8c055023d4e3e04f8dbaa71b19e49c54bb78a261f6a07dc0fb01fa196250dcbb70b92286a9c5c2e906394e260e18540a70f070c0d35385839206a2511c51914454e0e196831ca70347040d2537f81f206a29bec1e7019e024c6cd4a2f867228ba50dc33914354dee94d8c388fc31f847af53798a261aa2494cc0f0996303c26c89288f8f179c3e3537798aa24ec2668c60880745940fe840322d94dd656584d912054dce62884cb18b9245648a84c4a4df0cfc937537184d60fbc2e9536f872a0fa29b4c55b0b9d4d9e22586d89c9719ac72553658b8e170c52551958bce34946ec4dd588ce46523c8c3ad188519c6194869489eb1184338812b09ea12ac0ae8791034e1e1c6ea53638186150a9b0c3ad18714d7e28b849ea67303cc99c49dfa3320e2a27bc5cf13be13da727c5651c9d392e3c78cb708ce12ac35881251c9525562698954a6bb0ed4251535b8b861f8495047ef8cc21fba7f6cfed0ae92b6e26784d515b53d56171866d0ead1fee7aa87fb23452c6e2318b1aa6b317fc3124fed8e1e3fb28a8d1510d1d2c6e3338b1aa2a345446c744f58ce204ac27a5357a3321d3e94a80ce89eb1d3c27a53558f2a1ea29a9d3250a754d4604d90e8a69f05740d3534d89be2ed2662ccc50d61283e2f385c50d5a4a5c6c749fb93f60d1450749fb93f62a829a5c51916414a1e28b9286a68f052481753458ab6174299dc21f11e14cd62e28a32a65f157433785e5265b08ec2cd532588a246723a7c74f09554c8e224853aa643277c2e747b580ce1ed298fc03308fd4c76596833f182d1c26384926f16291c2619f87088d2f19cc34b5319875a4c4c90a857892ef0eb44bb5311898a113429f530f834e06a4984c04d023d4c162c1805704554c0e62384d1125d316e62d84cd126545f62af917ca603040c0a052f98cf61ae297ac2c30c3d4bce23b8658a5e3179c94452ef8f321e2498952ed89ce38d2975c45318a54b9602881aaa5c7015c8e2d1c507894b862f3866d0d594b76224840ca5b7157c2c352d98baa3d9a969c5d50b15463e8c7868ca5a3043c49d52cf834e06ac07380a4a297118c8a552cb88a64b262f3861ca58f007401983c49a0719742af8d029eab118c27a4caf989e170451f4b19995e24ea564c4d509b224ca54fcac9153d2b1e5638b18995f135c63d46af8cda1aba17dc2e30cce0bea58cca8f06822c6248bcb2b122e2c92654d2c71eaa4ac44a48caf19514b1e6258c7b0996316a961c45316454af62248a28962f2c5c54652bb89da127295bcb330b92280a95ac45122c54ac626d84cf12614abe05e80c503f61e2a956c93309a6316a954c0c30a75267e040899ea54f07ec0d452a581860b6a951c1a70356039c0fd4dbd8cba36f2950c5e71ebd1c761fa871ca537114c636529988a6323a3fcc4cf0ff23d7a94ac1eb07114a4e324848f23554a266928b1ca50f11b426f849ca50b0924941c5b10b5a4a0622783e4a4ff083411544f982ba13e293ec5db22a949e61cb84108e9f1d3c3cc4b218bae1f6a54fca9f164149de34185670cb149c634084eca4df0d145624a0f843e283a936d1510d1149ae284846f093a2fbc1cb8deea4d31a0432c52678a1211bc932c05700a6128a1d2c5d5074937062ea862497371754514841108962e6c1d24d2b8bb22e6a4f7cd2b1bbd25de6ef87b19b821ec21a1c97706852616111822113dd0d0e1a1898492ef0cfc1a38976a367))) (q (ReplayFast.packedGroup 6 0x334e110821f150929d62dc85c314e9333e2e085c70b92333a668d41119a616fc66854118b76171466c4dcb9b96033a9fcc03d27f1503e1338072a81b00f46ee4e339c6605640a69032a8172df408c52c1a8160564960540b9d92053c748540984a209341858210a80f00bc08c5405805a0f1aa01c039011550061068aaca7ff143c4d353fd842a09fa9fdc1b3029a07729fcc26100d94fde3328b269713199c3328b88a7e7006c9f953f586722b027cbc1cd028522be7cb88af1cfd478615791e119f94fce01883c6a72700cc0189392a7e317742c153ef841e092a9f6c1bf034d43c607f90f09a87111c1ce81608f9b17b46a185bf058e1f329f2c5d905414f1607b8140a68b072c0a152898876115a8f8c67709be46aa8a9c55f25b2401c8e380572506451e124822a9acb15941f085b08d63359435851078d3a14343ed415b82b61232471c61d11c615ca3bad1470eea4a223fbc5e713de4da420b861c8eeb0d2c9f2472f8e261fda392c47909891b862ad870f0e2a4d142ba46cd8bce441c1c482bd25110ffe8f885ce87fb015c8e543fb8556454a177c7ab0f0e15e4177848a84ef19b436691a2811f03941fd40098b9a0abc221841900120a24003800507fa09d439b87748013106414485cd055e03942218009011e1b84397872504ee05941ff424380b6090a53cc211049d05b6041807f053e208206ac03b01e6060c06d816d278a377204bc0d514f2025a7cbc153029a3e5a9f5c36506554b060a6901a81bb037403844698cd61b3497340f181e211a4255487d89da127a0eec0db03ba4b046ee485790fa215a97ec4d525f920f6367883c9a47348c34553e98292051c75c53e78f561eec66d9345a68a086c13582a0a7cb0af41c248658ab21fcc3fa87f70f561d543678864a7c7085414053df8b4e0932197c6a3065d33f61578cfc86c306e41b053b98cee4f7a511c09f1445493634d8dbc9757176c5d54b0d867e2c328bec5dd277130962848c249c8f460c023423d80be08f267ac05f19e9365602e924c86b706d41ad4a3b84ae391a218c67522f910be21886a7085d1c9e39386db00da00141204767829a36548ba87670026000c51d53e185a2033a08dc055230e046a9efc4e123554f768c39390a7b701541e253d983e24f4a9ebc603019d4f569e983871a7e0e129e9c367019d440e0f88388a19f184431250ad9fe63bec0a49032975f024c5d74077a20642b47c28077219d48d6040807f246910d603f808508694f4604080850a09364e09c8d92a79f04e419051d7a1aa475a9e6c6490c96041a9e5c5610772160a373c0d70dcd4efe28693bea7930d4457f48af82a6051c74a4809915e136c4045213a426011a9e3c6550c8e0c7a9e2d2230dad35ce2868d72a787136449853c18b4a1962530c1ef14c14efe282852b0392033a9dec6830b614eee2088046a773158c1138584842f085c14053af837a47029d6c1ad035203e46884d739ae605d401a53758c9a160a9b3cbc126730ce45944c058ac630121d3c477074d4bce34292f2a60b42e478d825721c54bbe14082a4a3b34bbc8ec4e318672423a186c30d0cb138be2e08c188db338bc75a8e311d010fb617a86d907d92f6619c8bd8a54f0ee423884a2833f067c91f525983824e940fd4c058baa301291ac0bd018a4a9a8e5c08524b143ae34e91ca9ef748d48758f7b051642a291ad235050a0a347bb52359ede0a2484e51cba1aa378a361c2f5008e1b0c1fc51bd817a0b626f1c4751bc52a6e3548a9b03510e961d2840ca377175480392e31ecd441e1a59146a1e3071409f4c7580ae160a521ccaf09aa31d42e08a4287e74dd416c426d8baa16120f0c0c305b1067e0f085d50cba067c28981ef26f206a40d6826d237a222a0cfc1e10baa067c1f982d3275a2b8a1f9c65d0baa145c354869d04da07ac0f283ed07e60bd436c804723960e9470c46d9a3da46ec14480aa87e71a742ea9213008e4d9c312426d8cba1aa4326802704da16220cfc1e10baa197491a819f0d520fcc169921c87e709b40f284ef07e617bc17a83ed220e0a245c180aa87e71a7416b9213008e112436c426d835206b40b1875a833f067c2ea873a833f17543169339246a065c0cf81e503020e0c1c083f306ea2df499484ef04da0bcc878510f8caa082c98250f1a0ca43c47f993af221d09b68e6813d1df6419486790f11fe6443c819814904d94ce691a81e10baa4ce416993ad844e4e8614082a2a67f071c8e05339a46a2df4688923516fa14340f081a5266707248e04b7d805e2df2013c027035206b4040816301f246f402a804724b30e5c01a52358baa3d9c96b8dc099cb17541c1862c859b0b34672521f95fe0cec549508f978613545de4eb7882215841cb858895730d1455c48ff867623fa697cad7068a2cd2602c01d006649625cdc71b1f963a2c0a68f9e95c70b4c153471b87223a7c0a990108723051c0a48eb683c348fc32e85d503c2145c354833107220df41e643918cba175428b86a90d3a011c5cd809f074a1d620f0d23f0baa0e440f0851925a601449d045f185a60a0415043f3922e0d1488342cd86720cec54a41e18baa3d9c1ba807f0c26060432e86a90c9a009c19883f90b123014023837d06fe0bd4209923507e6069c117933f03622b8c2a281e10e361d04361828301260a84166884b1aae) (q (ReplayFast.packedGroup 6 0xa14733483985120a2c75f460f818e1844015824f28261654307483380fe020c2ee82a2905b192c8ad4821913232c46b646e99e4a15c47984409810a02043248a110a0e1412191c8210dd21024419882d0b22165435582f300fe0064041802b010209341188ebb1d9e3a9c7318edf04060a2c35b8ed506c20c8c3bb482d91aa223472c884c90431ba420480c51042235446b888d1cb20dbc44f8351003200ac126883904623b5412c8ec290431ba420488330b2a20ec2dd883f018a00ac72c836f049a210441688211da920ee062802b119a233c4438e5906de22741a8824d1da91ba620488330dd220ec307484d866e227a307c02b049e031c062808301023b3c753884d0c1e0dcc76a8cb1066a21ec438835311352136015824f010a3b64041884c8dd300ac127808501061ba441d8ed9109b213476f859111a11ba6374883b8b2a22c2374c02b049e1adc0418ecf01023a9c76a833510fd1ace015824f0dd219cc46a85950b221acc76f46e98056093c06283730dd221d446888dd112616541ab8ed48dd335a4015824f018e020c30886e9107621342ca887311ae0d5c446484d9d9e173476f483b9dca173478646e98056093c0428f051d3a3b6466782f710e5102641d86e9081222d442688170d3a031c06280850102057c2a0850b0d02232c30688950b5d232e062808306e60dbc72c8d7d119a230445e88db1132213c1d6826f1dcd22d604280810a0e141432486530b6222567368db6909b205c0168019079120ee374884d116920be24c83c888131ba4204883a80c3018406c927488131024426881710fe225404180851dd601fc732802d00320f244178ee6912b213440b808500fe00b400c8081066a397475683c9105e3aa2426c0c7018a14fc9dc854288130214782807f1cd219d40168019081233441e48f01105f10bc20d88a288130214782807f1cd2031c01693b7018a02040af853f0a1610247834821803200ac118808301020d4444e8855105e08844104849905a0cdc417483b90de233400c80830056020444c883f0462088476188219d4a0cd475e46e9909a1ba444a8e1710921ba405e807f0032020c015823105be0a7c41d8ebd1dc2368c1318820912b360c466484d9e06385c46d808501063b8c77c884d0b9a3bfa426cf031c2e3aac4664849864e204a41dc07f01060a7c426883b0b8a232c424826f110d20ee41d816d04de20b2426c84d11b209bc44a4f03805648c435b85ae9d5717fc6c1cd8311bd223e7328ebd051a3b82419c833111e22d2736c0c523ed223e33a869500fe02f400c808300563aac72c82311d8a39b4447829e9cdb01fc73680831dd20a2c8de882104c63bca755c58d102600ac1258ed70032476c0418ee904b23aac9478fa29d57020c774820501023aac03f8e6d018a0a2c3bb8f029067504441985bb106120ce00c802b278620caa09cf150b263b5aa08c839003200ac9e1c24d1dae09648edc2311d893c4e0418ee9010a3c4c78a85cd11b6476c4684ba98bb62ea29aac03300620baa996c5db0b054b462ec87daa4db145c92650498a2a0eec8248baaa4ab49b46ef48e1886e10cc1d483ef11c12fa62ee8be8a39317741e091c8a3eb0a9467cc0e9014533b62b18227175525263538624923719744a4490b9216246c08888e6996335f44224b198a02458a52dc37f06e1266e658822114b5252614b822c890b197432f8cab14b208845a344838906252426c84db02ae055432d865f19f20cb44cd84851895266e241894909b2197c4cd810b1649266e32f89c69293055c0aa865b0cbe25246768b189293266c4a44ced8cb6121447ec32d19f112160f78cec8907120c32d893a8907243432f848309091d3e9f0874e890b0ce448f4483a786120c242932d11fa47d432f8ac90a4624f28fac66105de47d24cdc65b09b2043c086899a96b70aac120475fa42e1d7a4f1c20907f91e9e32e865f0f4d252632d865f169e252408589e292af3dcc31248fda4aa255c47e84d911ed23f64ab92550cb6283408788fc92af49544ab85c70cb64b4459a4957a4aa197432d935516b6043c4ab5355a4aa1364996c65d1269495632e865f24aa313432d865f0b8e315292ac65f147d478607291e089ef0fd427b51d78cde4cb20dec1bd1b9109ae1359254a323024c15343a18cbe0e8227ec4b30be90e8e1d184fd1c3146165f591b08fd700743f5512f860a1c4286ec5dd238d248e2ee8584886310c48ce490f921e0ce449150db8a2a0eec24e50cba3ae00d2863c5ff1b813dce2288d3e9c5b3dcc7168eca9ee73dcc12d825721553dce84a82612195002686d90dd218e00247b94e9b80b601740308e9aa1bf081c5564ea38cbe1a7475150d98cca464255dcabb150e08844f65051a76e0e5c0234fcb8cc227ba7e3c4630ab60eb42b983f526a93d4e6d4850f09ba29be02a849c94db119c6b045d18bce1742391c66719d51bce7a98a6d14dd089639192cd0de61cf41124fb78bb6162a7b0c51709453d4e0c68a6e9a4711148c24cd388a2182a668c4e32355333e66790d90b22437a667c5950b2644ba53bca771e652bd653a8f2695033ce47db81851f9529de7e381851f6129d67d481851f7529be7b081831ea529b60c490508b7b16f46688a6f150216dc53b4a6b9a4618822decccf14ea29b42de8a6a9553334c57a821d1551) (ReplayFast.packedGroup 6 0x219c69b88551ea235c2012c6d710ba197c169828310c61ecc0128dad1a5a219c3b88181031a3d6c6aa4025851e2154352865d0cb6197c16985d900ae0f2c21988610cba015c1188207004a197c14788550796105442e82d30506184c433877f1eb635c4686803b1bba1b7c381845710be02dc689916d09e203523bfc65d0cbe21541e584150d4a0a0c0c081a90ee2347c42f877f257e01cc12f8d3a90bf184c22b84390392217a435c2d30f651b5e36b886385a60a5c3d9c65b24551b5e1698863007e0ea442e86a50cbe176430984370dae34dc68d828f10ce21546ee86df0e061ecc22888691a66102c27885011a2606a40d880d51eb63432434c41725111ece69e843f25ba115c20b8d328daf217416982830cb648ac01f865f10ce37743b886d70302063494f8f5b0f663572433c65f02a6344424248638cb621861968da690bf197416a85d91c4e34c403f8d7890bb216c169865b065a19748b58dc30062006c32f83c91c26354c71044c9933a383a242c65b065a353a22dc0df08b628e46ee44838906196c32f885f090a13242678b4e890b217c32d885d0909217e32e865b10be12142658ccb044229a242fc65d0cb6197c26484cf133521762658b5890b70b4c32d88fc90ab00cc00f8a6690a7197c08e81f3065a369c0a98d4e84b3096485790d104ae3bf212cc85304be09647604853a11a0994769484f91da27840878994900f201c7148eb8909b443c116484384b2097c7664841908241ac12f8eae9083099412c8eb08813388c2048e8d04b63f92204c40904ba39ea191ce2d10860c8c4208e2d10860c8c75f484986a62e92423ca01130a28d2421ce2d04c6099412c8ed09083097475d482798320cdc5e3482198e24c4a40ac46d24d1203e05e807f01060b7c151480588a61532365c46109961222004c009102a1b2c41047fd8bb62102365c7fd0f161ff440a8009104e203c36588551afa0d2442146cb902e2174402885303aa0dd43658d7b0d96205c34380c500fe020426c810d10623e9419a8d5f06de147c29684e8904f209c40a87fd0052006408c827390be203c42d886907ea09ca413c8150ffa0024343807f005200640408d970bae2014407811910c2136c418882710c621042774827902a00242e38826906335645404273810a01fc04082731062415c0c68f588f0701fc04087829063021403f808104e63eca40ac831068e2052420c515077610d2418c78b0ffb1ff441888b2907f144c8bc483180121724418483b910a22041fa8892904321ac2e488268ffb031405e87fd196207ea405c07f010622223fec7fd1962212400485c710c60cfc44e47fd9962031405e81f30baa144c32e9179018a02f40f980090d0e067a365c8170052006408f4009801235aa359c3f5264213ca004c009005a00a400c802b1bfe031c016800907ca12cc2fb460f9b6208aa204c25f04ce3f7a16cc5df22a9018632586550b550026004806b018a02f403f80290032020c01580811ad6196c30784090cf2208412f82d91b623dd43ed82a50d2a46ac118877d0f1604640308d670d661b2c4058fdd15ea3eec19a87fd1fc205341838f928d97208412f84090cf2183c05e82d91b621a5403580c50cb61df43c58019005204647ba87db235600ac041807f054a08c403086b31ace205c40a816511591ace040904d1afe3ea40a987fc80c30064014878b023202f416f808500fe01d40158081049a0c24182858d200e125440586b30d9620ec7908fb31f5e3ed47d88f8f08820e4c0dd82b300c120ee365833510751b2e0418d7b1f7a1b2c7ca483b80fe356c7e18f9b0d9705343fe46b3961a21ea16cc8210812183c05e82d904ca099c02d808500fe01d400c80830056020411586b32142429c82e90a51eda42641268309060a11041c980d30b1a406485183d5036e0acc36548339b4a3e9a415cf5d209606247dc48218c1e212240cc231053d203606380c5102e138c26f853a8813102430783288d6702f400c802b05b208ac1914409818a031c70b86950cee10242a1460f9cb2204c6e780b28647097c13382652115008640d834710dd00261918021079a183c015824d0042031c30588b100121acc76f4009810620340428ccf00fe02042c9859100124182406c80d0b26164485f480da1f6165486046b38b2a3c52010c60f00420c8c32e80c5010a00a400c88211cb201bc3be8d670f160464415881910ce227c406810b0d6520ae00c8029023200ac12688331ae92086010860f104220ac426483380fe020472f8e2b108120ae30788d511b600ac12680831afa2264427826f10e1208605e82df1cb220aa307c021064602f4307882105be39646b548218646006401592d904560c8c010860f1afa21346be90070abe4ef4341858d0cba031c062808500fe01d401680290032020c0408695060a0c049db8d030efa4a4c3c5811f10163a0c72d8e7d1d0a3a1c73a8e8903720acc220839300c1183e03f80830c1e175496c82a31b11183e04188330c1e236c41f88df1132213c161826f1dc1183e00c802b1cb208ac41d884680430c8c30780c7018a008405e8dcb1c1a16bc33a867b10421832438cee90b2a3b3a359c1d51ced183e0598323018e213433886730d6618443078f12909b21bc19f88a0905720ac46f48419eae29da41dc07f010620e644788391cc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x72c05643a38496081c1d18e5a815b3cec0e681c31e3e02b479143a39e4a099479d4377888a110c79984fd1e69072e0a681c31e45032630c8f36815b396c06d80ad1e7a072c1328f25239a352c06482f30b1a3ccc0e48f210ea61c1c8ba933d0db6377400387611e6d072e0568f3d1cb6036c0668d0f1a1a0ddc17991cd1e4a00f4128824b0b1a16942d382111e662a0c0e543779cb6036c03986d5039248f43a98f20815b396c06d80ad03923c8215ac779038f4fbc03d8f288193169c6a540ad815a06bc72d8079038e3ccc2c8844506ee032413282071e49071e03c80ad019a396c6878d0d038e00cc10384bb1e4a058413285a90ef2084422181cb87463cd20e3c0ad1cb61f64064c0f500f206bc20740ad819a03040648e5b015a0ad415d82af1e523cbc795820f1bb6072c0e38f231e3e3c840a693291e4a00f413286ed0dfb0bcc12546e99a9203b2362c44f02c118561548f2b03c6227a2e5d3ef1e5104d61f383951e6100460dd805d05ee04d493d92b3259a004412341358016003409a454590b63c9a1b8c24723fa37da0f1ce5b1e76034401e826500e21b5436e81e30e823cac15482850596186c79b41e39e6e078c21e843f1e66169c79e41e381d63c8c79b80d10186030491e9217007a163403d8d0f1a1a172c79986c50ec221c425380130db61bdc30a80b505660ad47978f3d0b3e16943748f1f029a04b417986b706e215041ba854503c51ba618a814502024e9a30ac05b0ef21ca478f81b1036a3c84797831519f5172e0758f231e6e030c01e807b0b4e3cf415a877910e23c7c261858d04361b5436e92250dfa22c479385a71e7a3cec13286150b962d9c37448b184060ac412b824091433cdc21d843d087e3cd47998f3d073a130c940489f9cb603ac7918f3701a2227c79388b111420932458c0d11cb63cdc0758f23113e3c9c4598f3311620932459c0eb1e46396c0a681b300f6016c79b80d1018603043b3940d094e1b5436f92bf0e521c0c44482b51e5e3cf418c86b70c2638e42a048b18066030c1f348a19a1e343421d843d1e6a3ccc25d8d42913f01ec0a681b30562095c49287790b660bcc21f8f2d1e5e3cf444ec37d06e1226e0a68899827a3c7a129d21710c21b041298f330b1a0f6244acf2d15f23c92447c5951e7522360c08176911301ec159927a8f5b02bc05b843d087610fc7998f351e7a02146a18f730f5a3caa443cf2d06123c9a442c79d1a1121ee79683091e3d21d60e6813e90e7346472d8261007a21c23bec1c10ef921c606f807090d70a1412a82ca90cf0c24796486388920e8a430c3051e59217e03d8faa90bb33cc790485b9e6e396c072c0e50572096c6914855887a3cda429c0e51e6d1f6621f8f368c2f185c2c9825d0f8601ec0068f290fb20a0c8f647c38556017c2fc929d03fe0814141827f1e511efe79b858d05561efc00482bd1c7a10f421f8f331e7a019c3d68f2301da212c79790151e3e130c2fa47bf800200344b347ad8b1a169c7938f3b0556097479b8e5b0f661eb479a47b380fa10ec71e47ad9e76396c2d38f2704ba0aac27e85f509863c7c3bf8d2123f63cbc3df8f2c8eff3c7c690936a8ee3355c794474384c23c92047c08f0e861dc467e47438e861dc61338e5a8e87023c157861901ca41c2047c43d0e7a1d0c939870319fe023c1c68393082a4b7479a46f38d6e0dca375cf2f06fe0daa372c09303591b5e2eb8db48d4b4f5c314457189b2136c655434186760d0457e44c98de636e225bc4b7095e196225dc4bb09820842242d07b1d6a0544807448382a2055c0ac8f9088bb036c95c445b86722ac21e5c3cb05160a147a243cb9e7e0a2480c434f869e0f2c4bd810f12e50f2e085810d151d0d3e48288e502222402148c4670d6507ce6948ffa83bf077c7ff841b1e6d077e20e84171e6904ce06f87c310d103560a68132811706143d6403b889e4f7c2d3803302c1009642d865b05a60cb4045829100fe009442e865b0cbe0b5416980d5007612146f681df1ade07cc0fb81fb090606040ca81c11c3e362c70784e9066a129c68541f38c2607cc2a28149007a386c22d8d3f087a019c70a41f38a8a052401e86130872116c70d41df9bda01fc02d834f037e10e46fc81f3027e06040ca85231c36362c1b780df01e6132201dc19d007503561e586a50aaa197c42e808b26120b4c6d38485004a0f2c2a282d51c364d246b781b302a6036c32e865f0c26503436d86df0dee1c0c0ef845d0302105406a88ea8797022c012885d0cb6197c1699309090a120c2778e1e81ab2d8c70985711c41022e169877f01160b5416982830ee2060432d865f065a04741e584848117035406f8025007a196c16a82d305060cb43bf86d701161b9495f807104ca388236bc65b065a197c0c08853023a12140c681491b4e06fc6b743cb831a06246d391b71b15009643182d30efe0354431886b051e215432e8d77004a217416a82d30506184c1e586eb083a196c36b46eb81be196c32f8d710eba1bac1968d110f650f2e06f865d0cb6197c02b83cb082a35c43ae86eb065a4e443d9c4850e06052422b8d6f08720d3a3bfc65b065a349a06ac2d301a91b5e1968e1281ab196c1968e1a80770134090402585a6009406d80d31b3a4a4468b40258dae217432e865f05a60a0c0128dcd1c6e36cc948828f00ae) (ReplayFast.packedGroup 6 0x45d412582f31bd61692044cf3701763c840578f3300be3c7c0f1802f094e12a479c817f0252396c0a68f230aa60b3c79a8169011105fe72d805f1e3e129c79b888903c603bc01782c5081e06ec797802f02fd0d6e22886b71a910b3e2248b18858b02ec7908031015a01f40008f351bba1124280840b0dbe14ec20a8703176506be03d813082d31634126412f805e01ec39a40bb817605a479e812f1e4e017c78f81b700f202bc79981e301de008c01480ad111206bc06780eb1cb63c8c79b814d087a3cb46ca82f305ee227479741af82d20e4a05dc05f1e3e04bc79380bb05ee3cbc17981691e7a02b437940bb815e3ccc42a8f2b01763cbc42981691e7a017c78f81b700f202bc79981e301de008c01492b3094e12a479c845110961adc37440bb90a600bc0d780bb0e6905a644480af1e6604bc793816910b63caa0b4c05f1e3e04bc79381691e5a0bdc79782c5015a23ea0b4c0af1e66111402f8f1f036e078c03c805d02d24cf497d91eb025e3c9c2cb8246858b02bc7998445025e3c9c2cb805f1e3e06dc03c805d03c60bcc44492fb02d247ac99e8247848e00541ea412f825e22d20d7c0af119904be017812f02ff218412540bb815e3ccc02f8f1f00f206dc07781e3256612a479c805d25f602ec9989223117e0cd4377818106b60dd40bf8f22825f3cbc0578f3310aa017c057815d025e22242cf8f1f036e01e402e81e30062006c0118029005e02b46878d0d25f60b1405d9175081a37dc2538451035e1aac2a1847d1dde092a0d7c36102634cac794412fa79a01842d58653020d02be09882f300be3c7c0d78f2705ee3cbc79680af036606dc7918f2106fe33ca057c05f1e3e04c40d78f271e5a0bdc79782f3015a02bc064c8fb1e5502be02f8f1f02623cb417b8f2f1cb613c42c681e301de00c4429825b015e113c064837f1e4605343939175025d032602f8f1f02620bdc79782f3015a0daa057c1e310a602bc278858d1cb6096c02f8f1f02620bdc79782f301921f0c167807906ea2172064c0c91e790b3e42987c3059e003478b873c835f103409840af9cb604c4179805f1e3e00bc05681af015e34840a683771e5a3c8c79e87a51e4e0bdc37541af82620bcc017824b113e3c9a057c1af015e01ca0d7c031087203bc05b805f1e3e1b5491e812f835e04ba278c0310edd0c66309861906323cf222bc03f01be04cc22b8f35082a37ca1f3c14d1e4504c62268f3700620f9c2c683e500be078c06f84b31cb616a40988d211e561c148ba84f123d61b6c7938ddd000a091a2d4c03107ca12cc02f813122ea348436d8853281e3cea278c02f09e216a2362c6c500e11bf612d80dd0d8b001411f413180be3c7c07784a70966348409845a980be3c7c0f180ef004600a405680cf01a203ac72d8f23029a06cc0968d9522ea000436d8ddc89e31f649ef8f3c881b00bc37e424581d63c8c79d814d0d8a47ea09ac89f1cb503fe01f813480bf00c407f805f1e66130c1f2405f80be3cf42788029004602b407f80cf0b523c9c0f180d10203348c72d405f918e13c40148023015a03fc06780d100be3cbc2d48f27020604040f180311a1e3434308860d0b1a16743098f3311963cd4206841523163cdc179843d08ae1ebc12248cb89e200a401180ad01fe033c06885a91e4e078c22086c71cb5231e02f86b71e5d1dde795876184b6396a07fc0ff09e316a4793805f1e5e396c12d8f2d118e3caa07fc0ff0887113479940ff9e6e16a479392371e5203fc1c9c4511e7903fe1028e050b2e1cac99e80ff072605c62248f3481ff1d8472d405f88861144465922d0886222407f8f210b523c9c0818101005e343c686805f0b1a16747998f3b0d8a1cd40dc81e301de00c419a885f02e211042788e191e691b1612f8e5a80bf00c4221888901fe3c8403c81e3037216a4793805f0d8a4bec39b80ef005e0a047948205133a0d243bb46c58d8a233642a8f328d8b130c36248cb8886222407f8f21037216a4793805f00f2040c08081e31a1e34341628f37087a10ec7998f35098616746a144438886222606f8f368e6b0a0479444439e7a03fc79081b90b523c9c02f807903c603bc018802f05023ca41028335088609e42e68f350fb20b14916817109e245b2221c07903c603bc39a928d245a4cc40b88445088613c479991831e6916a643388888b4316842d48658916b00bc1264889805e092a0f1c889005e092c44481e31e7a0aec2d241e388a222240118029005e02b406782811e520acc797824d03c62252459c59f2781222679382b1246e3ca23b8c0ad027d1c1e09f8f1e81ab1734794401383764afc02e80df11123ca436a92170016004c39482b71e4e396c6ab858d0b4e1d84799403b8376017406f814d000e1c1c36a92bf242e48f406a812d094e002c00988b31e7a00ec799843d0ec222242c687708e0f037c6ee40078376017406f8001000e000c01e812d1e4a1c1c6168d4b267a16343b08f330b4e3cf4459c43f057649ea06ec25b01b90c361748103061922c606d81591bb902b60568e5a835f129c1f240ad9e6e037c0568f271e76097c0d740df81be396a44fc25f1e751d9e3b38e5a89fb0ac427e41af815a3c9c0d781cd039e070c78f8f2f22b23c8a3a9cc231e6902b60e680ac8b4b218479740ad815a3c7a27ecf2b03974ca479440ad9cb6)) (q (ReplayFast.packedGroup 6 0x8e40448e5b01aa3c9c07786810175035611c82c500e6485c79b8239094e10f444783d8817701cc90b8089002a08e42538e5b1a1e3434077858d0e2212fc79988a107b101ce04480150472396c6878d0d00e63c9c077868101763ce42588211049601cc44340bb8472022472d801500e63c9c07786810daa03ac79180d1017e02f40088d0f1a1a056406a936d1e4a3cc48e6820706262212039c6d51cb6227c044801501d63c8c11c80d11cb601cc25a8f3880e70564039401584720b1411c84a701761b5490b8f2b015e3c9c1558e5b0112096c91280111e6e03b421e83d3002a08fc17982f881770044056813d1cb63cac0578f2704b608e404480d1017e02f40088d0f1a1a1a1425e84b51e7203540388f25007e0ddc10688851e61023e04480d11cb6016c0478f36815f004405688670279023e3f4800110e1022618c8f33089a0c647998e5b01be023c793825b015e09e478f81bb1e5e02b40db8f210102019c4258f3d1e6e18646988f2901120aac42980bb0daa1b7491287411f460b2c435858d05063c948e3816084f3022411c40bb81123cdc18c8f331cb6037c0478f2704b60f445b38f3081130c6479980671cb6037c0478f2704b6214c05682791e5e34c479480890b1a3e8c91286d507aa12e479c80bb00e50f5605683191e66019c0578f1f036e3c8404080ce811309e47978f3706323ccc72d80df011e3c9c29e8088858b130c7994279815e0c6479981bb058902be0578f2901060c647998067015a033c18c8442815f3cdc05783191e66037c0478f270556396c12d885300b602b403d820510be353493d858d0e6e1c0495f83d11e620e546118dfd1e6a3cf42e6861923c209e42fe837506a21f4479743d1807e21c21c9c1b31e450dde00880ad027a0c0c79640af9e6e037c0478f270556214c72d825b06ee02bc0348f2f06323ccc033843f08763cf479a8085109502be18c8f3309663cdc72d80b706323ccc06f808f1e4e10ec79a80af1a850dde18c8f33002202b4261813e824f0bcc00880ad024e2262094c011015a129c094870686330c6479b43619eca40c218cc0df011e3c9c1558e5b04b6214c21e888f0d8d0c5602d872924f6090c3f486d5259a0014039812b047d05161378a1c811f3cdc03280df057a02b479d8009019e0c540a2808f1e650c5672d8f3b01be186c13382bd062a3ccc2d3862b14950c5606f808f811e0e4a123c28304f505c6154824681bf3cac06f8f3a825f00ec79140ff91363c8a06fce5b0012037c2c680ff1e4e04bc0998f330b220e4a07fc0df001202b42c985951e7a1ed479940df9cb6037c0328f2704be20d472d80df00ce0194793825f00c620b407f86830642018c78f8e5b015a343c68683150ffd03fe79680df01fe019c032889d0b5d03fe72d80651e4e097c0338f3311123cbc15b88550d8d037e0048e5b002202b46878d0d01be097c1328f271e4a3cb472891cd040e0c2c21c830111122214798844d1e66297c0808a7f1e45037e18c8f3d001202b406f8f2706c2033a06fc0ff063200240568e51089a3ccc0308f371cb600240088d0f1a1a037c0b88f25239a081c34188851e62078c01f933d0dbe21c207fc0091cb603fc793812f1a963c94444817102663cca1b5c211049905c672d803d150605c207fc3191e7a396c05682b906c234c479488891f46489436a80ff1e66111436340ff9cb603fc03843618572396c21c88890d8e110a18cc009015a459a18aca7f07cd0b162618f1e84c70e541ce8f3110d23cd2123c285059508e6008877083c710f43dc41459e56186c429844f088e3cf479a824d040e083c7928f2904c6168a099c44d1a1e3434099816109760932099c033049904be05680ef1ca104060a6887a81df09440758f231e6e00ee79682f306120c1478f803b1e5d035601e80d1116201c4791826101d63caa064c011015a129c2548f1f062a051205dc4c70022348454b8f2c815f096c15588530b1a1ecc79a87bf1e750226798803f04b60c64099875280d33c7c0dd877e80bf01f479a40239a8a3c82008c0af1e66215479b801100be3c8a008c0af1e66022479380290046004479e8f731e5601a472d888f07f501a60088f3d01123c9c011802900be3c8c7b9877680bf222403480af1e66017c3b38f1e8023222403480af1e66017c78f8f3700221d9c79140118192008c05d8f2b00d2017c78f80891e4e22240f180af1e66165c0088f2f005234fc1c080eb1cb611240f082df1a8e095c79a86130ed63c94380828f01aa17ea064c0af1e660224793888903c6040205dc0af1e6602242a24069911202bc799805f1e3e12a479c84a701123c9c011802900d206cc0dd8f231e5e154c1ad8e5b1e7a3cdc0728f2b1a7e0e046fc4069825e017c78f80891e4e03bc796812b05e601a4797805d03c602b493d92bf047202ec3b080c88177022479380bb1e42017c78f805d03c600bc42f85f91e52080413f8cf31e4a4ca4141837523c63caa11cc23b02ff01cc72d40ef815e3ccc0448f27025e223c0bf4069815e3ccc02f8f1f01123c9c02e81e301de0bdc097927b2662365495f92cd02fe0f4403486c51cb501a60448f2700be3c7c02e80ef04721afc0348e5a82ff017c78f81e300ba49ec966927301123c9c05782471e65022604480af1e66017c78f80ef005e22d42c683d90ed2) (q (ReplayFast.packedGroup 6 0x41568f2f05523ca41578f3d05563c9c43086c08003003c04480d1017e396c00088551e66002c00180151a321eb421f80051e7a3c9c25980691e5a296c7974003801a3cac72d825b00063c9a00ac00d01da0222001c00d1e56000472d80030e8500360058001016e003c78f808901a2396c07587d91e6e3c8c79e8005029a3c9c796889d00be3cba005c001016e003c78f808901a2396c179800b1e4e091400082f300163c9c79b88551e6602dc0078f1f0112034405f8e5b1e5603b412d87ad23f612cc690400b9e6e001642a8f33087e3cf42d381328007081c12687d91e6e3cf421e85a71e65000600080051e4e000c43083a2800700147938001001e3c7c72d8003029a3cb479183050f6d000e0078f1f00060e4c00180bb0dba1d0436a92170002001479381af002a3cac0448d1900160c3c18b800d1e66008c7928131011203440b886130c32340479e40238112346405f80bd0022343c6868207015e3cc40b481e2801b02240078f1f036e3c846878d0d026629ec2d0400b8112000c0078f1f036e3c8400080111a8a07ac6794003800a3c9c0d7800f1e3e02240688e5b00b648e4001803d1b2a3c9417991cc800b00040078f1f1cb6004409a80051e4a002c36d86f71e5a00341ba837f1e4606cc22e8779030201e4011400d9cb60014792820101120344000813500161b54912823f05e60034120800f1e3e02c4679823d036e3c82006c00f1e3e00147928201026a002c36a9225047e3cb4000808901a2396c02d814d024e3c8c394837f0019002e0028f251cb600f409a8070800b04d40078f1f011202fc72d8011001605347918d1900e61b541e88f31000a1cac966933d011e01ec03e8f2913c63cd2047ce5b0112003c78f814d1e4634641e88f311a42034402d927b0252460479987e310e1001609a8089001e3c7c72d800b029a3c8c68c80730daa00143bd80eb1e560344120823f0b1a049c095808f1e763ccc30b861b04c637f479e40059cb6001443840738002396c0078f1f00163cb40a68f2306fe04d404480d100b600446878d0d244a00343948127036e08fc1eb8f2103fe3ca46a2827f032e0a54354400d80f200347909077047d002e09a8001001e3c7c04480d11cb601cc795800b06ea037436d86dd01aa1bdc3a08f23059206cc1a4845c81bb04d405d40d586fe3cb2005c0731e5604d4000800f1e3e022472d80ad0162002c0d98f231a3202ec36a86df244a1c0c06a8f3301ca1e0479e40d58112003c78f81b31e4634640db8f21026a030c05f80bd1cb600446878d0d14f6035479884570c363cea06ac057072a00d40ff820d048213042c687d681770224068817e801704d400580888163003c78f808901a2396c03c80b11e4241dc8fd4073826a00040078f1f0112034472d80eb1e4606cc8fd8f2d05e60df400a807910b900560078f1f011203ac79181b30017034472d805b22bd00060078f1f0112034472d8f2f0376000479580eb1e460534005805f1e4d002e0078f1f1cb602240008f2b01d63c8c00591cd1e4a0e8c15a40018112034472d805b001e3c7c79781bb000249ec96687290daa005479382f70df900560058e5b002a00f48e68f24802b002c0078f1f1e5e06ec72d805b0112034400087290daa473406f8f248003002c797800f1e3e022405f801100f601f4000800d1e523cd400a8f2504120ff479880bb00e61b5491280d5239a3c9a06ac2f7047d02ee72d825b04963c9a039c08901a2396c00880ad07a201b468c80fe802b002c0078f1f1e5e396c13080151e4e0bdc4144015838e002e79780151e4e02ec06a8f311e6e004403d8f29041e01f479a8089017e0ff479280791e42002c00082f3001e3c7c0dd80d11cb601cc79580ed01ba348406f86d5247a37ac2538553059d037e72d826100e30224068807081bb04b48fc93f881ab02ec005800105e6003c78f81bb0112034472d80d51e5603ac791814d1aa2377206ac0bb00f23c8403d8f2900160bcc0078f1f0112396c00880ad01aa3464791837b111a492a06ac08901a2396c06a86dd0e823cec133861b048e0b2a06ac0d51cb502ee0078f1f037602240688e5b00b61ca436a8f3700e602ec7958f3101ab298c79d40bb801e3c7c0dd8e5b0112034405f80bd0022343c68680731e563cb4180830b015e3c9401e8261048502be103888480e7022472d80eb025d00560078f1f1e5e06ec04480d11cb6005402fc89f0b650056179800f1e3e3cbc0dd808901a2030c72d814d1e4634640758f2b04b6005402f8f3116ce3ccc18a8001001a248406e405f807e0f4412186d5001a489411f40159cb602240078f1f029a3c8c6908f2f0376034400880ad094e1dcc79091c10966396c04480eb1e56096c0078f1f01a23ccc18a850100bd003e04480d11cb6016c00880ad0472129c00a80eb1e4601cc90b88a1015e226c0ac81011e5a3ce4793830709723cbc79981b5056e003a057c0af1e4e02ec4508073011200540758f2301a2396c02d80d504ae3c9479683071e5e06d415b872900f6072a06ac0d506ea02bc7938073244a02ec17983d71e52022400a80d11cb64ca4792892520b60ae47978f3d0d6e4e9206ac0af1e4e01cc91280bb05e60f5c79482390d0a022400a80eb1e463cdc72d8d0f1a1a23d4168827f27fa07fc258823f1e7202d41aa40bb802a) (ReplayFast.packedGroup 6 0x29321d9c3c9078a176c7b341e3883a01141c781e30ebe0eca36bc5c10dad037e06f90828dbb451425146dba5e6432a36bcc0106722d7a36ac69d0cb211ee23e847b006905fe6e9817f1e92107482042dd8996135452e40418082062468a40eb81d60e0416e46cb83861552363c42916c51b1602782308d83126408e4275840a0ac413a46ad8106459a2e7c4170b9d19ae2dc866324a918f643a83248c470d144fb46218b7a447a02fc05f034918660d281ad0a1a4cfa02fce0700bd185e25392ad18f6134449d4225851a089230ad2ad18c1183621986f5085917f686d8653175517ee0e4920c8bf3114c31045f190922f3a2f6c4d5233d16a62d48b2e8b970064a0245b3939e17044b445a98b82280a2d2ce8302a23e6a2d1c14f1ce5165e01481188b2704e408345919466171c60b45758ede3d922a2c46d186115063c3919e85bf0b7c14f453da4022cd227ecfcd27d2404a27ac303098913c61968252898727040ed89cc8983192c32186510cae4f8a25fc99906720d1c4de44bb89762c1419e898c89770d1c19c89b28963197c3e242bb8cd20aea094c0f7025112ae33586ac890b197c40a447583721b9a234c43d106d02c634080b088bb14549ae43eda43a0fb222bc07f2405113e16993e4888b1a046b244438bb22b8a06ec19d01b910fe2368f5288771a6c322864d0c1216c4227860c8873133427a44278bb217c2207c475277d103617493a88817176497743fd88a2414a1fdc1b9266d0f9e3358dd487b3145c923439182960e421eac69d1bc50ae615c937687a30b9c93b40718a0201c21e5c053234d0ef614b8006874714442aa42898512500a1c9c051072e109c1e3437b822e045472740e38ab216e426580e286ef0eb426a918486d74754347436189be04f4109435b8bb20e821acc1eb07150d561268d4b0ac6161218ec5ff16fd0b26095831883971a6c1d041138bb20b4c0e58ae281e319d470691cd1ecd038e16491888093118433284d50d1a4bf43ef87dd0fce1e1c3c7871f0d96462425580f10a9201240d981470226038c37d835880d3070c034431986ae0b9423443178abe0a1c2d542198492086218ac5ed10ca47a2185cd250d150bde289919a859f04249a742cb80f60f1a164d2150ae50a361468cd90be6337a146c5e70bda335a112ccdd19c6179467040d7a0fe40dc0a68efe80870954100828d01ae010c11242c58d02131215dc55d0be6166a15cc2b909a6136462342b9925e132c49842b792ae18b215ace7118b6312a157c51509390ab624c817085170154417416982d20f2c7a1427f8abe49a213cc0eb03f509965458339155d098e2df932e848f0c9c123425386d60c82123c365036904f62368bb5093a01541e3803107360e5c1ca84c5039a2a5c09e874b008e361a11ec7cb0eaa475a107c10f15bd072e11682310bb24d0204bcfdb20de3dc480e90b5216e106404b406388a2083c0e781a9047a018c0e582470102466407642478d6e0a1a122c3391459090e19c8a2684832d9419c8c0a847f2f2c033c3391665018e11e86b7039e018c72c837280c708e435b834b00ce018c43688b710061fbc26384d306c222aa11ec1cf0f0108e635b92d6841f1434289905883971adc0e7884b01020dbc0d488510a1a47ba0e3c6230d51071625a8f96837714dc9eb41b5870e0e140d7cf730d71023e224808e82ef07240bb41979e221064787417f9ba640ea0b8c05524420f220b4c0870796405c146902a82c30e7c1f24135965a04ce59183ad164904c64278131021a04444894131928a042c5a5412fa5c24a5c6ef412d886e142c70c842e82534f1429b813c824f0d341ab8c20820306a402681a681ff014c02781aa81df02f406281f881cb176475140df9ed6106c84040dd81ce013405140d58bb21b5a064c4530c3902fe3d587451bc215d205dc0bb21ca42ec12b8f1c8177210c76f8265212d02e62ec873a816f0eb42b940b5877a439a058c56507c216aa057d11121e60cd483340ad8bbe0a9a047c3971c310226287855480f700c400f811880e702142248d388007000c7be8f71050a3de2038c1c9264501b6856806d1f32055c74b406d82a2052c7404069a2ee1502032c6490cae0c7a02fc1c523cd016e1698384807716dc2ac88e2806f019405740239c66121200ac5dd0b11004e28b92ba802318f4613400f86762c1a006c5df271d002e32a86470639001e074804f014a45549144005884e49e2001c00321da0a2c8554003851a0a2484f400180060bcc0058f27001e3c7c0008089239a3c9430a85ca8007000c04480ed00163c9c000800f1e3e02240038f2f000a3ca430a8894800b001c797800b1e4e00140078f1f1cb6000c791814d0112034400880ad041e003479086ed006e00f4792828f0455001e0448f3700163c9c002800f1e3e396c0018f23029a000405c80b501a20aec0038f3d00da1b540098f62801b351413f91c10a1a1b92005cf2d001e3c7c72d80031e46053404480d100163c9401e8001056e3cbc1558f2b06fa001400880ad06520bcc3768f211a8a381c8e0400b80020aac27e4005800a04d4793400580063c8c72d8f3700760e8a001c001011203ac79582ad1e5e0aa479482af1e7a0aac79380b900063ccc00286d504a6129c064835b1e71001604480eb1e5600041568f2f05563c9c43988948007)))) (q (q (ReplayFast.packedGroup 6 0xce4595446783da1eb438b861700ce07b400b852d0a661dc470b83c3064e119c15a84e7028611ac3bb83ad0b7240fc49c812b18bd16e62e283390b722caa30bc1ed0d6619bc0f680170a3e14b419b8c0f181a305460893350b71019e0f68067260513de2ef917880cf07b403384f70cd607b400b8717247e14b465483390f5a2cac30b836516fe178c9fb85c30d121e8c3f281d10d9e0e2415e92048c2f2e242e18689083e117c3ef8beb0752361227bc4f70f5a07b227bc3c30e2e13dc6218c950c2e31ec22986df225113de38b866b03da1c546208c7924221b7c27b47158e2a0ce448b471586721c5238bc51f002d1c5659185c30f691ace19b8c1c8cdf1dec0f6466b8ee207b60f6863b802e147c71a852d09cd18c61108a1c816f18d405b462f868a2aba2e9c5df0fb516e61d68beb0b371e848bf41ed83da166c57f8345155e00941a389ac8b37005c5e28bcd177a2eec28f8bc3211e13dc2ccc5c7143913de1d683770c5e18c43d8857283db2f345e280171796091c27b859903da2da41b28b7f0a3e14b42f18bc3211e2efc33287a30d1207443f2883d071107b65de866715fe1a2c1a287df155e1eac2ef8347135a027c28f8bc303da18d46cf8a1c8b332f345e58bbd178a005c1e18bbb075a147c2968bc3211e139422991268b1f2b948d840e3844216ec720401789e6005c0718025083e005c07183af004b1a6c16c8025015a477443b44f9813e288c0d583ef09f113de9838bac81c7038c279c45f07a511ae19c8a0288cf0ce4575445f86760ce454543d3955e0d1457f40e381c6196c00b869b05b20f4c20fc33924910f4e34d865b05b20ebe4d683ab868e2bfa071c7af0dbe038a123cbc50b862f2a071d23f002e091c9818017247e091c19c8b29067a0ce419d801708c62a2c4c385df013e038c0f68b2a848f2f345e0846315fe0d141a38aaf135a177c04f81ed1786038e0f785291b35018e2ef809f0549005e3bc87af10ae005c3dc83ab257a19cc1e183d300c6107c456824700c6107c635855b0ce629041d6865b0d362e2c1d78c6901c616ec11d8f4b08be1ea453c870b21ae475c2e693e32179107e1d68795083e39645c9441f88c6038c64393590bb20cec56943d398ce2f1463f846307ea13cc3cc8789083e15741e986b322de2e3a20fcc7d0f4a17da1e9c55d07a50eae3bf83ab13750f4e172866f12550eae00b83ab26390ebe9ac85d90f010eae03187910f2a4c5a071c55905ca19bc92e863a80c72f043ca8bc8802f1de43dc83c30f0a19ac2e980170bfe4af40318d2b0f01018e2ff80630bfe118c0718c9107ea13cc3cd8d2b0e2a1f0a071c463075a17fc5bf80e30b8e34ac8f68a4907ea156c27990f50f3209bc55282e50cce1d5a071c5ff16fe3f1c5c9866706ee31dc29193731a564c64569821f1491005e2e98017189231bc9b08c690b72198c071837718b2148c63240178ba6163c62a8c4f0b72198c00b8063867634ac565401790ae31442ad83f5114a22a445385e30c061efc9b483ab075e1ef43e087390eaa1c5c66d85990b360804359846708d6311c00b81bb267a03041e9841f09ee021c0b289c703d6018c9ab458f88c61df46488c8b0ab63f1c3d985e30b1e2dfc6958b9715ae0b948df8d988f67156c359477d8de23f1c1d68c870cc6038c1bb8c5d0a4631da378c5c70b72291a2e9cc67189a31fc2e98c7d0bfe1eca2e9c3f508c6320c2ae86630d66178c5bf8b8f05ca1bc438a85d304de1df23d9c33b0efb34ac567466b8f0a1e443c287b90f661df4231866b066e306c1fa84f30f364d6438a85d91b322b123e1cd9915ad19ae1d68337183e306c60c866b2072148c49447bf87ea234a3d9c77b0f0b2f145de8bc1179a0eb42318bc907ea1ecc3c247b98f721de21acc857036a0d9c9ea93e106b11ee63df93390f721f0c3e287950f5a1efa3e5d2eb18951e561fa83ad08c638d42638785a6261e543c247c58f7e0ce459847c38ee21efe5e48bc5177a2f045e58fc70b8a28723dcc7790f5e1ee499c87b90ee20ce436f8fc716611ee65e48bc517822f2c5e684630b861ecc4bb47b7805e4c7a3dacae523e51ece5de908f0996148c5df47af977a1eb619c8b248f4b2cb4263926312691dfe3bf8bba8f230cdc609478186762b32379c6f317891dfe19b8c0c8efb0cdc607477b866e305a3bccbbb0eef0ce45914773978a1dc619c8b2c8c2f31543c88c828c2b185c30a476b852628723b4d3af03591d9e1da82ae8ec30e043be4197832e39aa390cf550fe90ec6390922e871f0e3c1d84753899e4362357c23b0b7e1aba01ec03d27f51d2e7ef8e7f04ae3f423a1c2c314d51d060868f928e7b0d9419247378a361aa239ac50917a91cae9a38fea8e533a4c12a8e908e4f095c80f416990723dec0a881688e0f33442718649229d10f6420906f1d72095c83a43d3887a0f4a381c0a503491c062ee83a08dfb04ac80840ad813e02b237dc2611db51bde02a92e48deb293464585bb1905192e32a864b0ca2195c38885b08de70cec56746ef9776114c5e54587a356191c2c346ed8a2e12922e7c5cf0c391bae32f80fb09260f2a103c563040e16120ddc1bb27a62862374cadb15c2132c56e46e789aa2a3a0c1c1831065063604091b4830720ac0c681831e991b9619c8ab28dbf1b7c9b290ef19011b7e64a90ef0b8a) (q (ReplayFast.packedGroup 6 0xf66191846a84e30ce450e41dd802e00e43398517247e0d8434d81ef03ca07748d691610fa20dfc237935283bb48fc01c80170a2e01dc06e81e503d61a6c32f86a90932124440681dd0f4a11243bc8195832a09c420c84171efd09c688a841d1f01077606e86730d360dfc1c19401233a1ab414f85e0832f065c44b8417083a39ba0cacf832232106c88b4077807248fc00b851700ee065427f81a6832b005c91f80390a2e01dc237862109c619cc1b081e502cf4d4c075c37f1c2d034648e808d8672243203bc6730d36145c32f86a91ec201dc0d68051078e33c43fa40779ec24fcc31084e30a2e19cc1b0865f03d601dc0d593af0a62063203bc1e50ce61a6c1c98051032a14141e387ef26a500e691f801707b21d8c0ee80390926218c2174039a47e00e403b867f0d6a415203bc1dd002e145c91f803903520f643b1811500ee14b43e040798006099203bc69b002e197c91f83d90ec6045c28b84f70466077401c81a90f1604543e186a9030213b430a8013076a109401a8211042a07248e0853107ca01dc35c83870c160f4419540778f121adc06880770f462e0203bc5bd2272438c89f8f8b2172059c880403983ba005c91f83d90ec604543e181170a2e197c27b84150d361aa40c089f500ee19fc33e867b108a4f142768615002616f49b7904720d23c6c8998f8b076a109474d807901ea034c01c8035227202340ff827080ef005c91f83d903ca07ac28b865f09ee01dc29a8845019d01de34d80170cbe48fc1ec8763022e145c27b823313ea077408a87c30d520dd40c084ed0c2a004c1da84250a0a458c8b8845104221ae41bf80eb00ed077600b923f07b21d8c08a87c30d36145c32f86a909ee01fc920809508562054324865308da124430a81dd10570b6c1c441dda47e0dd40c08365268a1e2435b844d0b5616f4843912b1e36411c0a681b3007e077240ac69b0a2e197c354842b09ee49040cc80130a6e14d433547c38a2e07bc3e181a90faf147c29491c08f87214404a85270a52033a3b1c69b0a2e197c354899f0ec61f5c7b087c3085606b40f581e50fb314d406747d78d36145c32f86a90ec611bc23987690856410c37647698ed206aa3e1c51710f91d8e28b81ef14c21d860d3842b09fe128a1ecc69b002e145c32f86a907b2178237bc7c31405188628b8bef093e12942398471078e1bdc028876887b31f5c34d923f002e145c32f86a906ea06043ec81170c42192433f867d0cf64f142768615002616f489d90470fd60f6489c87611f1610644968c3702562e123b0c0dd053a421c78d803d21711886310852d002e188440b846f0fb2045c3eb923f0a2e197c34d84ed0c2a004c3e8926b078e0bcc1b285050f3a06d429885330dbe064c87883010f221d8a310c0170fb21f5c91f85170ec2194c23684910c2a2054415862109fe06a2310c1eb0c4220a695a86b88c430dfc3c4844d0d6e16ac3104815802e1a6c91f85170cbe1aa406e829b0f7f0e249f5838a8ec3005c3ec8117022a1f5c91f85170f7e20543e081a91052005c32f87608f8314dc8e047618d361d841c187c1035d20a600b8115247e145c41481a9105b4cfc1c44829a47e005c32f869b03d607944148b7f0d5a500414f4829a47e14d44148359105721fc19c8858905348fc0f281eb1026033a40ac5170cbe1a6c27680130fa2172c1e3836516fe1e741ca81b508a20c0c8b993850a751efe00b87d90fae1a6c91f85170cbe1aa403f80dd01260a6c3df83890026200e29a87888fb31f5c00b85170fb2192433e887c8fb3005c3eb87d917de1ffe29684ec8feb0e243f7c36527251f663eb80170a2e1f643f4c4a327661bb23ecc0170a2e267c3df81ab035a4fcc9d747bf87521a6c91f80170a2e197c3548099053a0a6c1e393930f3a0d945bf81b50bc61b7c1808323148a28f452487bf14811f5e00b87d70fb11f8e19c862e8fb31a6c28b865f0bc21aa23ebd23f10a2149c28f85290ead1f4628b865f093e127408b87c5a7260f1a3e1c22313e11bde37b83c684b30964235c46b1439091e1238bcc82c34d540b047c18102020c00480af10fd1ef61a389a08f1b019c3c647b9868a2b520ddc53503751ed61a389c48f631ec41a387b386922a2a3d8c623130d1eb64e989871392272c47486650da11bae42b86ea8dbb215c36e46ad90ae1ab20c6c85703191e9642b93d48dab215c36a447b90ae11ea36dc8570db50f2e42b83ca835f215c0d7437b90ae0dea0dac85703690ade42b82b680e7215c03947a390ae393a0ddc85703751e8642b91668d4b215c352474f90ae1d3a3cdc8571ddd1e6642b8b9e8f2b215c6e5479190ae4f823c4c85727a51e1642b93d88f03215c9eb477f90ae35ca207c857081d1df642b91ca8ef7215c875477790ae4e5a3b8c85721a91d5e42b937c8eab215c4ef473990ae2ea21ecc85707b11c5e42b91a48e2b215c69f46b390ae3502337c8571c4d18fe42b863e83cf215c0f3466b90ae2de231dc8571095185e42b919888cf215c8b440cf90ae033a01ac857006907b642b9144826b274c1a38b3480cf0444086890c804b2cbc1a389ce802f18ec0f6841f002e019c0128616802f005c20f81ec802f005c29681ed08be005c03381ed0a3e32a4272850d078617648bc8e3b067204d2033c46700ce005c34d850b0ba6185e22f81ec8b73) (ReplayFast.packedGroup 6 0xea4246476390aa09c495b46d781fa4e42036c85500da163a362c0c105b509161228a0a8b1f1a1c88686d714950b7665385c905ba1d8a09dc7d10b9212fa036c5910abe1a0c00484f30bba45f42c1813b00da4f2c1dd928310ce1a7418bc4110d8901b609d85910abe13cc2ee85830d06215432e8687195213942f78317076e48841ca879d2226383418083130bc601b4498893d125a24cc49c84530ff10c5e09d859109e6157c491822922fa1a0c32e80090ee21b5429c413b89e616442af8923045217742c1917d0d06215432e8009027611b49e583bb0f3600d43bd81390822011c42d855f0bba160c3418316827713cc2c8855f124608a42ee858322fa1974343800909de4e8c09d85ef076e163a18bd181062d1dae2af86830012161496d869f07820ee4942876a8d93197400485830d3e1a9c36448699466172460e48678abe0f043b548658baa433a430c01b0782213c42fd3cb0cba00242c186530c9a191c364483390ae0462162c5d50cba0b140b3883310be112c867485f85a646e4827483382ce0b4c162865d200e4b6430083b7209e20cc9db43ed87da011a42ec1cf0a7d216e0e793108017158c126800a90af1a146c9481f8baa3d3c40f8584891f123c32c4849909203dc08c8053109d21563e58687106a1642429d257054521467178a328f871a1423687c28e6f175432e8736907b002441e8f4f00ae1dc41aa8324907b195441e484f8012162c2c2884b87821e6241cc6551071212677d8ff302a641ea421c8f70b8224da1aac5d506a921062ea8fb70b061954323883d9a960c9241cd10f0b090c861aa8320906f15842ba4835833e46ba419c5d50d4238741b783cd08660a5c904482f817208aa09dc65d078a0e642778445027602c2415d1ef0c4920564a884d51285141e28386a8901b00242ec87f58cde18b2378c01b014905ce0f2850d02e630221d5c6f1075629123e8c7d10fdf0ce41a289ec8fa327fc19d89e88be303048e045918b2217c43e5c0b909e51f0e32f86590d42127a3d2c65f0d3a11bc32c43ed80de0fb23c7cea30a711de638880348ed7197c0f6879a8ec7295c2678a588d8b011c18283308b4f042c0ea8fc08b230f542c8459f85421b1415143d5866e4c1a162c5d70c4904ee2d3859f058a04ec18983d523dd1d8632f871106621e6a388ca6f093d1b4e330918e8a8b10fc26e83c70a891b261e584a28c6318c465c84db129918c626789548c4311445bf45f18d0e1b7a2f0c43b0b5916e619c8bfc8b331814067440d881a4ed21b1c363019d163e3b886da8a7b133c369442b8f9630d21f3c099078d0ebe195911e86e702349ca41c183820dca0b3c5d70c59037e26e8544811b02340b3833d075e023691f80df08560f9c20d84db123a136c046441b8b722f0a1f3c3e723521f7465b853d08360d5c8d1441b87ce2f145e4855b0cc2106a29ec53d16d115be19d8aa48a7b46a43ee8cb71ebe0cec2f18d2b154913e626382f6885748fc06f835907ce10ac0f7851319d2131c2aa442b83de005c5e2842b0696222c1e9442b8b3210aa1f3c01726350d3604f85190351037e06f9394848f04ac13b40df9b8a0d6400b80df06722cdc27c8b2c81bf13cc1ac834d002e2f145e58aff179e091c1f384c70a7a188404f80de87cf2c743f3871f0fba1e3c5e5866707ce2f0429e846f17963d841d486311a690f9e5e583e70a7b0424318863287cf14f45e18da9177e0f9c48e453d8a9615240e88ce70ddd0d369ca8017069a0ce459b8b2d15d613e629e83571f390d362798017178a2ef45e58b6915fe2f3c123866d068e0b8c58e89ad0fbe1f741a68bc109f2132c847851d177d13e63dd858f17d62eec1d48a2307de2f242f39368869b1e5c23186c905de15bc1d483ad017e2eec084834c88573e745e7434d8a3213e2093c34d16f60d340938bac869b17c41a68b98883325a41a38a0280730d1455240178832117c01c8419002e1a6c1ad841e88371dac57f4419875e00e400b869b06b60f4a1d5c5c118f90d66575832f86722da2119c9a1068e2baa01cc039067a0eaa0eeccd30d7100e601c8167883e26b2038c1bf028500e601c80711c6903b60f581e506fe4c9406740df8a2e2fbc24f84730ed101ce960807320da05448044077843a087c5964073a5823aba038c039002e145c03b84df09c6037c24c807301da06a4038842e81db005c91f803900e61a6c28b80770ba6197c04a80ed14260e2a076c017247e00e403b809500e6037c34d85170ba6197c08b8673092208cc132882b0ce6005c32f869b225e0df419180ec80e7037c34d923f002e145c03b865f09321aa40f581e5065e01cc21740df80ee1a6c00b85170cbe1aa406f876121d1037e00b923f0072138c26f81e501be11bc0b3418d870206ba06fc017247e00e428b81eb00ee1a6c32f86a91ec210ac0d580df1c2d03b619d8a1c81bf0dfc992818c80ef00e471a8017247e00e403b81dd0f16045433985170d36197c35484190352037c1c3933f0a620d642f040df802e48fc01c86730a2e0d840ee8419035243c42718077092212643c581150d36197c193940100e207248e0853101da0e243c887110ef205fc0cb846b01be053422f891c81bf210406f40ed86fa03b43c44419802e01dc248803903ba045c91f86730d36145c32f86a919e20e241b287112802))) (q (ReplayFast.packedGroup 6 0xd6a421c985108e087c54448418bca03223ecc5370fb11e36033878d130d20f600b8c56906f086c1d48830906b050c67d93c527d91c0e0a18cfb278a03040df87028deb1a6c1ad43ab8abe20da06cc3ab0de9010606c8040862b19a418a428981a60a2239cc05b0e711b5e24986d682eb00c40ba40278d42009a33bc0171909016e2b0805a88bb11c422e40438556010a1b0c67706c10c562e283149063018c9b88a22903f176c2c244cb903e132c5df481f923e134c5ed4815813a015421b409b8cb21e7424993da80b3026c02c48038292411a3fcc08f008d1f2e4018a188f7307bc289937f14c11eb63d687b3951e0cec58147ad868a1b92255c5e7095505ce06081728ed70a5c677476182824f14239914e8eab1ecc4b9833b1305192e26a84cb16a1190e2ec8853089d1706321864a8b5314d40dd80c103d61d522b8c4631ac115be2b888148a1b0d2456142dd91fe2c4a0a2c56f15460d14574408d811a163c04685a9028a023434382dd0a2e14322d9d26d033d0516046858f011a16cc2e085a9028a32ba2e0c08d0d0e144c286c6c90755051604686870b221b242868757148617040468145149229042ae8b1a8eaf0ce45e342dd811a0b723a7c853054116ce04685b28d9349340cf468d8ec61dea2d9c5a905bb0d1c2d94145800e28542e08b90811b48fc0a28dc50a2e0b7432f80070d0e0024046848f0bba45f443093cb22f202e401a92b702ea0ce45e48bcb17762f3c38e8bc08c831aa419583308c7b039c15146038bbe26a2278c7b9064113b657d833916ed123e2af874e86432a7419d8b0e828b051419085910abe051416e92b71246086c003848f0b922854333868d11ed123e2af892304362e54333868d12710c8662985c9147d0b760a2876084e34c4c5a941458f96164434390c7106904ee0cf8342826f1a1c046406d8f4616b2003c00704e201b433f869b0b2219743438009026e04ec2ee917d04524f2c1908771006a07b42c7865906b609342bf84f101ee128c39a850f05b904ee03685910d3619fc1388007028a163c19081370b021a9c2af91c7250627e45be86c908de0924115804f0ed204ea190c55f00124f2c2c1928304921fba0a2c13700da1644003926d0b2201b433f80070baa2df488781450d364ffc16ec06d0b22431c42180070baa4f2c138867f0d0e13b495682dd065a07dc424832085bb17543128603218e19fc1b2883d039a14ea09bc591000e09c43b5858f00da175434d93ff0b22001c138876b0b1e175442786870cba01b413686550ca6158c312824d09e204dc07b860309da2fbc29d41e38cba15fc24741458a121e942bf885e80b70edc996400780da001c1b28640800f001c02d858e820b19fc31e405b80b6001c138806d0d36164432e80090abe041429385290a3e033c0a281e305ba1d5c3fc42dd8f22440a0f1cb7d238e11fc3cd414580da041428f85290b22157c02d8007003608a402b858323821a9c07f813a820b164402d800704e201b434382dd09d2051408281e30c83001c40f41e38abe00240f185830cfe1a6c0da865d12b60c0409641e38cfe17745be91c704561dc4124863c820b13a42af867f0d36197400485db265a04b41db82490f361dc411580350daa1b5c082810300ca0cb4310864109ee458c214883117361eb449741458b221634036867f003e013c11480570d7218145c1859104e215ac1f2814521ee3ddc87e81e321f1207e40f8841066e27fc2e48b0e908328042e48b1e903f0cfc50d47f9935612fc58685c914010d5602780530359016e003805b0b1d04b62af8e0d072a4a0a02dc5910abe248c279400780da1fe42c890c704e2001c09685a88017180c3124007a18e175433f869b0cba18841b2800707320834126800b103e471c1aa805a80171954005863d16fa0d56672888a800f00240038057076e02e43b8835516fa18f2003c5d50cba3d3c4208561039a001a406c1cd06491fe60368591218e16a4138859100da1fe4096c06d0b22431c09647f98012431c1368563049a195433f862106ca0c9431e81370c2e0f32138c7f904e216a23fcc27100da164486392b68e7b11e442b44f18cfe1a6c39e84f084e309c4036858f0a6a14dc00485910baa18b430b812d867e2142003c80d0c5a001c096427180da19fc34d85910cba00242af939904e211b41e886c90fdf0ee443346c98abe4b6c2c190dd0d911d3e1dd932c84e31d3c2e482708e9f1fbc004806d0b22431c34d833f0ff221a431083650a6e14b429187b917d21d3c28d47f98b221974036869b0abe4e6400483bf076e00d48be84f28fdf16442af85830bba13ca346c10f09b21a323bdca9906762c2a3b1c34506722af22f0d211195a136c4a3431796822cc41fa8b5280db21542c7859110aa1d8c036850f0bc20c5c2ee8761a56e1fbc2e487b8862f16442af868300124f2c430858325061dc41dd82490f4a0c5c43345e18a1e164432e80090d0a11b426e843f0b1e436c618855f07721dec3cd9279008e1d8418285e0828b1fe42e489f1028a29223fccc8f179609bc56a476390aa163c3b185c910aa16443fc85dd1666172442a8c531272325c56a84d9021e198410e868c8ff321543b185c9166616442af88550ec617246298939192e136408786610ff11a3634687df0f0e1d1490782f08ff31a343ef87870b06) (q (ReplayFast.packedGroup 6 0xc8622d917f15710c5e22d87e50d9e2ae496582dc832307641a2851f03b2023418b923f06720b740c88abe862f09c49fa81d884e3032434385b3180a09c4213923e84e3197406485d51c4a4b640ec808d04e20b8c1a283390ec62adc9288ab284e30764131c345261507663338263019248fc0ec8317124107660ec82630cce02341388b33109e1d0c54542718192145c91f8b31011a1a1c0f7832b25160b6c07487b903521f5c20c41d99662098c064923f0cce0c8418b885f03b209c42ee8b410e463d9c59f4271811a1a243ef87870bba162c59583a9124a09c45a643178bba2cc4046865d03de4de4283883f1d6e1234023868b06961f740bd8cb7062e0fd46158b428643098c333808d0a9a0c8400785eb19d6114c3f38a6b0e3e0b0c373917e8a9b098c59880c9247e199c046854d09f2023434487df0f2e1e1c06481ef0a26147c2f485eb951a0cec58045e9a43e0b3c3d9454da47e2cc416e819106410b3e8a582cf233d12365a986cd16ad106659983498d9a2cda131c0c90d0e16cc0c5d23f180a109c279400f801e2a52064d1af08320324602818b0eaa280c16992d9049e1a1c48941d98d0e245a0c5d1af083203241a392d9180a093c343862305a6244c4b440c983160d1c0648b3283172744064c23301920d1c20c818b138d064634385e706561dd20c5c0c90cce0ce41a28347031625d432e85dd0a0e272c36888e88317199c0648191068e10644b689d70316262a0c8c0c9011a199c34583470fca1c4c0c8896b13b60d14131897913b2074e2ee8f6683230234333868b0fce1c7c0c887bd09aa45fa0c8c0c90cce0d1c3d8818b811a177448f84531399032633388ff031603244c4899108a613548c740c9966202348d783750cce1a2c47f818b01921c8c046868b08320d243438917165e157c0c883a9002a2a2a0c8c7e70e3e1f7c3c38731091a063c0c881d3167a4b0c2a641d3909e108a064cb310fce1c7c3f286cf104620944b187bd140a0d2426a80c90bf220142f485eb03b2074c8f1418b8316261c1a4833d0b161774543418b91fe199c4c383a91646023434583490fbe0cf459887970f0e197454385dd0a0e2ca4231914b0316122a47fc419164917965798afb15da2bdc59885e515e11ef64828a068f6b0d2c6c044198d0e46bc3d887b5089e4fbc20c82d312251ed648a87bd122a1ed404686670f62177448a841911fe26dc1a389d1124b114c48f491595d623fc20c91af0f621a1c3338915124317740468b33109e247e53582bd05424fbc1914915889e0b4c9f7891386563842482c34712dd23fe32e87b10bba30cc2838eb70c9a011c00a91cf16c605ec34982a691fb1a1432c84c5060e011a47dc281116123de1af809a89b3315c26c893c8a1b23dc28689be91ef0cec19e897e809f21543b4804f0149078e0f187348007020c00144ad8d361ae425688b28007002403f8002897b19fc25e832485bf0b0c854416d810601fc05e82de8007000c191816c91eb19fc1b481dc91db459431f83a291d7030495448e58cfe4d2419248e3929e0fd44a048df92fa3b5c12a8ef2918b1a6c46248dd841a27ca42ac0ff259d1dae027876a9017176440547f396de2dac3f9885516e9236646c8bde8bcb15742f248d997c22f8c3918b6c86ef28845128377143d21e634d93e28bcb17941fa845307fd1c8e391925f04c506fe9a28143037e222a42ac3f510f1028642a80a091af41bc80e814d1d951d0611d812b0e81235665a84d312a5234633f8875063d233e06e85548ad31fac3ce8568919b13bc9d18b9a91974c4c64d48af915e3efc75981492019231e15982b121a522de3ce90728fe7430c5b84197974617cc9f387f282ff077c0cb814902fd22d62288542912f25644ae85e712bd13f627e88971d1917c6263893f0c2902963b485f1014922c68fa82a08a0f1a7428348ad8cea49c2207d2ab10b9101e2978407081d22ae77e907d029a40d2451c39f098910de042807f032a228a11ac6a10d3a1a7c0239051086d06ce3048853224106c60d881b3045e08d41fb48a98dbe0d7a401d00510063c6a453d183122a00c48b645cda272173488048a58a4a148430b487190e229f2450ce4904ae390a27ec4fd02a605347d0489f896e16c20f9c23b11d9077e0ef81f31ff1227673c82551cf5186630c838881af214c06b489b992a310c2298c7a9133145c28c83c2912f4fa47504895a58a1002447c5d50ac61622446c939125a114c4994407880e033a444c55f1a061a7c2c1488780ae0f1a436c2af0ffa07b2429c86d10a522168438f1b029a411a37dc6fb1c9a3b2412d90a88df7432437d9092879301541e4472b910a096c39548859fc60524813487d8bea01ba21bc437145117362e6913e90f73b1c76685cd1d7921b68a4886c90e7176c4d4487194aa0fd4532486d9912325a429d143192508f611e80c88dbb1e643b88d86814341243fe83bb0a2a176c9538437009e1b7467680a1018638648c9439788de214c1cb850490d734143d1879a90d3005c59b42ef8c6a122a05bc0b705dd219e041807f054920de2ad89ef106e363a430c55d0be6475a42fc5dd2215202e405866f2322033a325c64b168a133c5a3485587761cd2429c46f27551b2628c86c890a3157c242484fa5862caa424c117022a1e6216ac5d905aa130415048478662) (ReplayFast.packedGroup 6 0x88426a44eb94561b3451644d58f56363c5e4444f97f61b345fc43778bca108c2ec82d306ee0d6c0728ff7008e0d2c9584377889e1794211848709da2c743ef87ab0cc202dc2e885e0816f2c743ef8661016e0ce41bb91d317c1113e21184870bca001422784eb0485113e21185e5090e13b422782d3000a1a1c2b78243265613522f2d24f090d178619c83768b9f173c2e8c3390442363c5eb45cf94a64d6c52840b78f5602da2d9c339068e26e2275c2d3089e13ac1ad4487890e2cda2a6c1ef05a63d1c445832b060a0c8a275d32b112a0bd2246c8d5099e136c4a54487811a121c2758b310a9a2c743ef87ab1bbe1eec2ad87e50d9e12322a6d35b168113ae211848709d62cc2278c32b071513b616992e906963e72246c48d166513ae58e87e50bb20b4c84486e089ab13bc37d448d8bce173a243c0051659116e5f892cb17f110ae9658b3088470b74215842308b61f440038345163a1f7c3d583390442363c55f445b884610ac54587d1000e2c743ef87ab1b222cc2215c0050de5108e0028136816f0eb405b4421875a20f220cc32b07090e1e19c84ca8643197434e881708de30941e887ee85fb1a7440b846f0f35094e09c8252800b001491f42fb809a23ea150cc6309a624f210bc51b17d1005632988491ec1001600284c7042e1a1c17b8015011a1974564851710124ab42f88685176a0f041dc81150ee21e6447b421988da0ee442b818b87820ee436e4005802a1a1c0c58217000a1a6c1b2867f16fe0a842d9870119a60b6c6b186c50abe47b407481b50432066c3f7846f0a3e14b400942a18316001410b869b011a197434382a109e6177416982d10b164b1c8c393dd25de01fc3cf87d910ea1a3c46687e7121e22343c942a18a2607bc29184eb0aa9001610b808d000a145c15085dd0cba3eb2167c5170036045c3b4419b8a2e0e0c0d481ad022a4702043c6f1246500163438217033e062c15e808d0cba0a842ee858b07524b1c8c3800525de021c712819b2635068e9868b30833737643ef87310f0e066c8ca81a2800b177432e851303de4de42838027000a011c903930e85431a1c10b819f03160af404684f105ba4654131c263166109c60f785131811085e0c587b10bba0b442c58b63042e0a9210cc2e70431062e0c584f283b31974603858483a711b45da871100f620ca007c7e50d9e003c2784191a71621d418d418b8bba0a848be828081930d9433f81b4802b0324343801503b2177428b865d0c81005600a80c9011a06440c581d910be13b40e985e506721fcc5b9419181921974289819103b3051400ac01508d5068e59881a306722f5a0d1c61308464a6463b419b8bc21534210842303360fd49bd8cbe83374a64666400f801e0ce41a28ab90ec62afc4208ab0801f2cc400785eb10821dea0c8c5dd0d52193449140158cce032404681d9002a06440d1819b04e2177475b868b0fba1d341674271868a2ae426d89028337068c0c880c9002a09c40ec8667011a1a243ee874d0336177475b82cf85f61c020d1c0c9002a145c0ec86870346131c6128bef072e064c19587d500460ce448e41a3802a032434e819104e2076404687010337199c34487e70e3e0d1419084f08323032491f801504e207641718667011a1a1c0f7832b070e4a2c17b834b098e13741988689068a0e8438087dd05b61d3407482fd0f7236347ce87d71211041e19c8bf4802b076433380c90cba06442ee82cf1d6e00540838ceb0fba1d3417d93791c61041e1388015098e032491f82f70bc100560c8827103b2066c00a855f020e0ce446c4107811a199c34487df03b20b8c0c8819b002a155c3e9855f0cba17741678eb701921f743a682fb020e4de423181a3083232843918c9e8833199c046868904d71f9c38f917e834732f43918cba8337041c16780c90322177432e81d91d6e023433386890fba1d3417d937904e2068c064923f03360ea416781910bba2ebc04686670d121f7c3c39189262609ac64e88bb0fb109ae1d4808d0cce1a243ef87872626041c16780c90322177432e81d91d6e1f743a682fb26f21f9c38f917f18c9066e08382cf019206442ee865d03b23adc04686670d121f743a682fb26f209c404685dd0336068e215891e83370ea404686890fbe1eec3c385dd090e4c4c31a819b194232948ca826b0ba1066e1d4808d0d121f7c3c393130bba247c94d8c64820f032491f81910bba19740ec82cf1d6e023433386890fba1d3417d93790fbe1e1c13882e3091a45e422d83a9002a194c32a86470ac6157c97780b30336068c20c81070f6a0772246c08d0cce1a243ef82e3091a0ea400a85570abe13543e9448d811a199c34487df0f0e12342a644d5811a199c34487e50e2617a42318cb309aa326a2f4ccc9198e2184661454d9196328a246c08d0cce1a243ef8787091a13549898c6c89ab32b497586d285f7011c1a582fb06624b1490582f488b70ce422d448d99924c4c659445b97da4c4c5f144198bba158c3cc809925dd0b3e0c8885f019106460ec808d03220b3c19c834515722acc26a8418859f09c427841918322032491f81d9068a07bc289808d09f2199c34487df0f0e1e5c98586e508b60b3c18bc339156d06460ec8345032209c40ec808d09e21064374852d011a0764138866709e233ac18b930a8833199c34487e70e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x45ac1aa81df02c608c20efc271045905f61968ff280cf05f44c38067164905f63c689c7021624ba090c3910df5044600c8029103622f443788c1024204440ef40a5814a05f22cac01d280d0cd6046822484df06147c3425d86aa08aa0b7c0b710e1049e0198127047e1934322869b049610ec1ed85ad2291049e198835f0066092c2008127143a09742e0412780660d7c12584010d3a1934322869b1762482c140806f0d2605bc05591830c0e049c19a85b10b2a0b4c3a8826f15a109763268645046e097422285b110fa0bd22e0cb69143a08ec5e345b9a4762cc22c8c08d0bf115e632e85658d3649f226bc4d70c85154e2af8675239a4a0a258d001230203c2247c79f22ad0efe19380c887671a0c2af805b091e4cb41df9283228e0eca249c81f000912365938339177d113e04692f081df4abc07742a18542037c26c44378d162c743318c8c881b4f2458a41a38c8e19540d193c687bf3fd4833907d0df23bf21b1c8f3067223c21a8ca2f14190c7e6228b8506ae2eea12fcf0b063e099c12f90c4863f3bc412e8ed484ab1d5c59741e781ce495a06ad40911660c042e040438402010c12a8b5a818315ac2c884870d060192036c05700a24bba032c06d0bb2019425885170cbe030434787df0f5603541d493b1094503562bc8ddf04362cc405b833f044228da060c6f50bb2145c32f84c726be1bb45da864f07524de43188fcb091901b6258856b045a02dc384406580ca124c243856b096248fc08a81170cbe0354300836280cb12c424385170ad61a1c036849d0c9e019405b835b0459019628b849d08e211b43278115022e197c196840d04921ddc8b880bd018a379c00b806480db12c42b580c101aa01b428b92350aa61e2a036c56b0922121c06086870962035419681170662045432f886b07a200d41bd856b046242bc03685ab01620c4c1ef801303ce1d9445585c681ab113c05b40c18cbe121c08b8115092212c42b586870c020d8c19685ff0c02124408a85170cbe15ac21b803309aa0a0406a80c1274a202c9a485ff0ad60c7c32881c721e642bc88291110b8627ec1428351157503560168601022e197c19880d50026159401983e10b7228a41d340d5819e079c9bc81c901a910de2488437022a045c32f837b0ee200d43cd8249276e4e7492d4363816e35dc11684f909aa044c9db809306c512c61af84b08de317c437b46e9829e054475c44cf899e4502216c5f526de10b20b0c16107c9168e32e86f089071edc10643918dd20e44241825511be12a474944839d8a12a4748439192fa098412d8e5282af055c51d81511f2505565cd84830b460e440aa8e8e8b47120c2d18e768dd31ba425490190e4e3a5233bcfe71dda052481641f383e6239a2d2cf090b4a055c0a58e98880f005c33b840718891c4e20487130e46052c0ab8e9504ba3a4a391c72b1db6097477a47139006052c0ab8ea087e737041f983cc8de3176c8a646e991be42920a3c8af09fa1024403826704ba051c74946e782fe2e1451e89c5186a30f43a08c36898708ec0958f9283ab130c0eb81d51829169e60f89d31276169c59a41918cfe0d940c8440d8c92103213ec45104f91b961d384490a7d15862ee92ee84a71974329864d0ac2094a370c3810c791b6e8be803504521ce2129c6850ee2094c01a46d38bba158c11385888da3194c8e481ec8c7b18f43a746898d3a142c2e946438a9646848cf45e58d0a1792320d20903c2150a2c9c2e90b250c86341915284331a746128321043118d6237869d0cbe499c93f45498a9233048f4401590960052319c5830b0a015c36d416382c64c3a311c5190bb62a6a1dbc3b7077e1dc2309cd85001a0ea41f791d88be3088410f8a8a8b8f171c4778221120117a601782e711a105960b28b548bcb0ba49e745e19bea104229dc6210a7510363298657081912863f883c70941174631f82a28b9f30f41d68c4e8b93085445845c784464cea2e1c56b10850e3e3af838e8b2711e42c945b9877a1dfa2d9c5df0a6e14d43fa456f819a1842032c36f00c9153627793a31c3d13e626a83ca89db47fc00644eb81f64c3a26ac03323a109c63e793ac810f09c404391c08917263c19c89b4890f15ac09b445b867226ba227cd2b04590bee17d92ee88470eb42454421816e46ba165c49f0e220b2c24e44078ad610821dec02d080d0e5e1dd886c86ef14241cb436b80621cf2148c4710ecd091634e91832426011c34d844d10ba1a840e78a730a85090e1698642820b0d94082424192360ef20d1d409064902de05b8005002d041e2d98992817f157414840b7884602dc05f85c30b8e02e412240bf800a108c05b84870172090c2e49326816f121c00280b7017e16e451882210672068c5fb855b1fda136c49340bf816e121c518810706d6108c24380bf016e1a1c110854d0672068c12089270ab618cc7f681091b52134c5f3436b820e02fc05b848717b20ce45f283ad09f20daa083c0b7090e0d1c19c89be817f02dc24380050b7102de2438005163a1f7c3d585e506ee113c22d810709d6173c58e87e50d9e1f7c3d580b708a64b2c50482210af202fc1d481090dda131c3694107963a1f7c3d58107067228948ef8bf288b74c9c26a8b1d0fca1b3c19c845a89d70ce45e544d586722f4a227c3770bca2c743ef8487000a07bc19c844f09d6) (ReplayFast.packedGroup 6 0x1fc7c58083220201d401590e305620f5c982875b05063c6c13a80d30eba0fc4959404185e602048348df70dfe4a7c042913900fe3e2c020913a81430eec05085fd00a603f2163c2c70bf103f607e84a488fb0c9c198447b8d3a4794723444f858e113a1c8c51317d10436086839088ef199426744678cf612b20f1c69d03c510ce32b84bc886311dc451423d8b7e08f217ec65f05f9104e33c8cd082471a7409393ba80b7154c02d91c70bba4f2c0914403800e2c721f6c32704250a3e70b828e878b4a541c481c30b310ec61948dce871f197477b435d86ba07da1a1c05b0db50afe08783b1057d0ade28a82b685af42548578dd1281109be0f787b084532eac00241df85ae18b20c8c1910bd20932096c071268a0e2206ac5270ce6334470b93b90cb61a6c2af843103be0ecc06a92db025a461c18088b681ab2df48e3847f07ca035494141df8862157c293867319a2385c9dc91ab0cb61a6c49185dd20022d9c09680d50732218c2099164838f11bc1cc40118cba17542838010832b00ac00c860e82fb2be4023411b93ce27941fa89dc8223238c4ac40bf899206544e240a798ea161201bd06704de41f2008c037022202fc2ea801103be149c3fa4011814e00dc0888011257a071c2ea865d019a073c294888b008e1d9486790070d524ffc2a7811b02f9029e01b80bf0baa029c29385290fe9029e01b8111017e004495e85d503be03340e78047014e04ee2b78dc0814f00442ea865d25b2401c2fb86751b9e0734114812d09c60c044ad40378222175401b80a726b2190431640a7806e175405f8111014e100c32081df0ade189a053c037014e2a7a01bcdc1022200dc45a856f00224af405f93630c76011c8dd85d50cba30ca01bd0c7017e00dc1e240a7814e144c1a180a70a26023405f838f02761f8428641dfa6c6119a09dc5d5006e18b2053c011257a1a1c926819f02224d8c05383ed1b79044605f813b114a004495e811103be0f160e385d5071208e4314413b8a4602fc08893b90275077e34090070abe4b6429280110baa119c31680e907da4b8c6d493cb0dd5044629085250baa1fd205fc38f00224af42ea8019005a01fc00480bf2772148c0cf83ed27fe0f1408887e1117102fe05f865d018e03142a1869b0baa077a05fc0c7018a150c219802b0d3602f400c81c70cba02fc35b822b11161d948d74433818e03142a185d50807197471a854f22f10e8e28784dd0aa90e3e2f18dc083bf252435440378a4e14a430b40118022175484d4011838e0e8c6cb85110baa197400893b91b820e3c02d84510d220f943088e0d1ece40040e68af906020adc5be9051006d00460cf85110baa197420192d90a0e1aa4008864f0c9a19440fe81df011e10ca201c5d50cba141c20192290c590ade0fe8be8838f175432e8551056e18b431280852426071a05fd2d90bc61e046cb800504e2236c45e88c9017e230a15cc0c70c2105f603382b902f909fe32e827e88d32e8c39782ba84472aa44fe89eb0446285a22dc9fb14e22b9c10e8b5c812b171c04a44338bae10cc9cd860c88af0a443bc42d9949a3e7452741f18a32177c16c41e983e207a429380ce877f04340858aee85b72cc404689ee839b157c2c18b6701e1048e8008f6701e2015c3f6411f85a617641b286210cfe222c0e181cd0ba102564838911043a23e202cc51900b210d42988533023e02540f580ce823f14cc28c8531086a185c8d986a4812b016428c8d850d3a1f6c3df91b305b501662bc85190d46177c2eb84690c92194c32b91ed045a016436292a51ac6063404a8e090daa04040919350812b192422b405980b21efc2eb84690c9211bc28c81eb03ca36fc04a86b90b32334a04ac5310f110166234847d08de14646df83bf0a620164125801d08b611ec1c4811f012a1e2223dc1eb03ca1e5208fc11f0c31116e02c85310a3211a423785df0bae36fc32486c508af063422b866b024643a202cc5310a3211a423785df0bae1a8c6df845b0af208b432491ed0cae194c70486d500b20c8c362818d0cd6048e0918503085d11a62349197012a140421744698a324f442998531019d116e2ef87d0889717741524087810e1ec2007c663011a003c345444788b62622209c54f0f9d0e3e2ea8dc11c2e11446e790ce808b11a4022841d071d0d7627785170fd103f608e811901fa127219acd7709f10b6604f88e0858b197493e428f8c12448211ac47b273e00d20fdc1c303f507f632681d90bba016c49181fd24520f3417a854706be186c11f41fd8d3a1934322869b07da460c70c844b0c4a16ac42983da836306c420941d98cba03e604f81d919ce0d3407c82d910be188c99f80cd0469076604f85dd1b760b140fe865d051e076497f887706ba49f20fec5dd0cba38940fe42c58cba15940ec8df9013e197416c925904690a3e0ec809f0a32177432e86c925a2231488392f700b6011c70c82c51bf1076619a85190bba0a3c0ec4335810a0032147c05b0db60a3c67380f906990a3e28c865d09ee17740f2828f10ee0b4c35483830f2213b4322864d06be0f6c9098695088e16ac19a428f813e14642ee828f0cba0d74354427184e2300a1c8c1d709ad0bbe2bb871905dd082641091a2839b4cac2608621050247b419281cd0412222c31f844284e30ce45b041df8cba162434f865882c7)) (q (ReplayFast.packedGroup 6 0x145c41a87eb01a21dcc1278323070601cc21e8221029e2cbc11d8aea80b338d4136860910a6016205dc0890a2e02ec8bd849d0b0230a205dc0bb011203b68bd8e008177135401f8886811301dc044850902e102268bd8089007e12741bb807702e102260bc87112486127a03bc2f70d3201dc28782b3094e46b43b0803f08d602241bf8383024602ec2fb8be919ee09440908b7d0e7e1c1a05dc0770a1e00fc17b917b05950226044807785ee0acc25391ad1f2e17dc01f82b3094e46b403b85f507d609d49b783e90186007c05180d1023a129c3734077804a1a6408e803f08d646b403b80d100ce05541c181e701f901de08e803f235a01dc963824f01a2028634c846b02aa0e0c38940778d32047423591ad01a2028434c811d08d60acc8d6915d02aa01dc2618383170e133410740a184a203ca03bc357026208ec0959027204640847a084552049016612880ba807f46b415984a700b214447cb803f0bee176c07c403f80ee1a6401f890d235a0acc25380591f2e05541c1846b043a067432d806907f2028203bc21d00b2067434c8077023a17f48d682b3094e3e5c01f890d08d6196c034807307f20e0c050d04f15d604ac0a8901880ef46b415984a700b23e5c10e819d007e243423581ef112201cc2d1806980ee2a2a02cc2b3094e1a648d68f97007e243459584d1043a11ac32d85ef00b205541bf83830b4a02843ed8b310bb608b40f980f302d64fbc33b806901da4e24177845108920a144d2887a81db204c07640699c6a01a2050c6a70a32142c475915680b3016428c8515023901660b882b3007e243459584d100b2060c050811c80b3016410e822d0566129c8d68f97007e2cac486846b00f616541f2826080b300fc34c8b2b0566129c8d68f9702d219cc409821d045a243426885ef08d6196c71280592726015436b84250a0a08d44fa821100e60f5c5544169843a00fc48682b3235a05a45438a8505922a820b4c21d045a0acc01f890d09a211ac8d6816900e62aa422d821f02560c645844169843a1a6401f890d08d646b41c192410df64fbc0b4426189a201cc4b08aa903ae1bf210ec2610a32145408e86a1043a1a242ef803f121a0acc25391ad0cb63e5c475915702a90986159821d0d12129c32d84f70a71087634485df0cb6144490c909104c100fe32d803f0a22087434484f70ba6098615984a70d321554365854306fe1124023421d8f620bdc01f419d8a220acc25391ad045a2df42fb85db028203e621685a30bde0fdc2548464807f067407c803f052211ac15984a7056a099416f821d00ce3f6210ec21d069e3fac1308e8a85bf00fc34c83830566129c8d680d11f2e0552132c2b3094e1a648d68b7d028209941c1815501a109962fb91ad22ba11ac0338408841f0344033872b1d15067634481718566129c71a853881f300fc14886990a320e5c07c8ce70d12027c1c1876922d602b207cc0d10d3211ac1488397235a0acc01f8519094e20d407c8171045a043c5ee84d10bde406c38d934b02560e0c55382df173905c610e8221041e025207cc22d094e067415a8fd8807f0a4408e83970cb603e428c82b3094e11ac15a81710bde174c132803e872f0acc25382b5030503e608e8d1116fa03e48b54291877e0fc42ca8291072e014c2fe4291877e0fc42ca82b3094e46b49e28515052211ac3b683e501a222442e9807304cb087413243e588d60acc2538699235a0e0c8bb824b07ca04821f8c3bf0a2a127c25283bb0566129c8d69301094e034400b806902a90efe28a91ad0566129c41a83bf01a204ac1fb85d30fc50efe15991ad07e20efc0a243f181a213445c6419d84421bca01fd0b30d320acc25391ad278a406c0c0846b06ea3b2401f93fb20da0dfc1c1819d032642c437d90a91ede417c9f7847521390f5e09588a11d3d0efe2f7860287270d1c4b241599d42056480942c3828206fc00d870284470a743cf41f3845a3e7c7ec812b0445060e2f782c482a308fc1618a8a821b261c592810d1651053e96081511db6053c749415184c2054437d8383114105460a8815920160e0c80f40f382aa0e0c07940fd84a203f2000c001045a0e4c7e78fd91fae060c7e98fd508aa07ca1c9c961155208ec53a435792160efc4d1810f13010bbe5428a8706ae2a8215cc221075a0bc43a387490e1e0bba079c0f30df50ace71f848c8563166c087854084fb0d5c57f427587d200cc12741b98d6606ba0dbc5b7047d062606884d30919055e59a810b13a5052e237873507261412079c0fd02ae03cc0a5872882d740bc0a48ef481fb1d2c44e826104b63f3a079c1571c89031e06387a304f903868149075029a3b7203acb31011a363a022c48101be129c89680d1227a011420e9135188630ec26d84b3227d010688f84a705e60204041807f010a41a48808f8b0082411c184830721c644949c38205037201d480280f3031203840b583fb0b9a1c3435592cd057216346f84075a23e129c02090470606020c8808309060e231c040938700fe3e2c014802b1caa0bcc03a89191a22145c2368d87093a15fc5564075a1c642e498287331a0d010603f8f8b0106440404090690052447c1798df701ea1bfc94692230082401403a8305224a4e1c45f82b31a0e060439f90b880eb02048348df70e0a47ac37f929f251a06dc07a80852272) (q (ReplayFast.packedGroup 6 0x62c26a8395076a0cb403082d506b6028a04cc32d01230d6c030c01700c2031a041c02d07450086036802d05d200842928da90a3a366c08c40218d0a0244236806d05ce0ba40418035072a131418183130042135412c408380420b9c17480910132172a010c083012200b417486510bba062c0048041101e0fb43c188090041020e17382e90122026432880cb1c7e062c03b88171afa020a065c2e7081601b4118409988da14542ef84570ffa35dc97740918cbe194424a806d09be00b424c81ad05ce024404c86a881070ba4328818b018a0cb41b780828177001c0839151132d02661738da081234bbc2ef809680db00b4173809d00aa015c028806d017e1a9c26f81ad012d00b61738685005a006421f8091017603f402b8051050214dc14f81af070209e2048c2e7005a027405f84df087e19548e485d900da0244205805306ba0b4c0654091809a024404c835d0982090a05dc2e7005a02740778051017503be173802d013a03cc05f84df0caa47242de843f08da03e4353926501fa126407782cf0a5e09341ec809304f103f6173802d013a02ea07cc2e7005a027403680ba813b11b42ef809d016a014c97740f385ce00b405f84b300c30a1c03040ef85ce00b405d8057017e137c04b40bb805a0b9c05f84df08da039c05d84a281cf145c6e240bf88da1c44353851700da2ee437182fa805b0ba4173802d006a02fc6d4807b03de48fa063c5bd036502fe06385dd05ce130405f802d1bf2070c31f87151031031e05f8651074207da05fc6510c060b9c05f80c70742130411888b0818f00b407380c905ce0ba4328846d0d4e031c38b817722ee070c0af40c78bb2039c05f83ed0ca2180c0638299016e03b636f8094818f00b417386a703d6176432881e501ce032405f83ed05d200d432a868508da197c1c2834b06220c3c1de80cf275e4c441ee86e50932031c0d585bd053a0c8c16c40e787da02fc17382e9005a00d4328860306020e0c26a80b706460d42065c2e70ca21a14236865f27c6167a05fc5dd005a0ba417393cb006900b63288603005a03bc40b8db107020e0c041402d805a19443018da901be143c5f48dee8177014c08b809681530ba499940a18d0a11b426f84f50425025e2108134812b226c88e4093816e0b4c44d90b71e324384801911d04ae0e0c1b18153210900be04485930392025429f84fb12e20ba409c8685064a02248f885930196361c32f802905e600bc0de86a90f22185c72880e90af618d436f84fd012500be04485932656032c1748d870d0a1ec45f7801b005e0eec0f1857b116100be01793f30bbe167a04ac0890b260724295920c8127025404b40898d8202241b586850052006c01781390e4a11343d380a1023a024c140836522d62df42c083bb04321b841d1885c814311e417480310d0a4edc13f9400812704e4342872506d6006c3d380930bee0cb2044c139006200bc342808907924fcc1458725089a028434f82451c3a0a042cf86c28143197c09c86850e4a14540e9809308f20ba42d08325039e02a409c868505d2197c39284790a2a074c2d083250b3a024c05083230c560d8c04d8e3f0dbd02a61bf832d082607da050c37d065a38d41b7409b910a1ba40ac409388f20ba42f283310b41022632e813905d21a1408e86c107761c941d592530136248c12286c280ef14b41e680890fb203a429a867f037214dc30b80a901260284863826d0ac60e6c05d91f1078201da05dc69b230e4f6c9c08736814314dc29a869b0cba015c2bf83cd273219bc0c591c481274b4c04490c701ce02a42ea85370a6a19fc0508093079a185c337884d2705024e1e6869b06ca024c6de80890152431c07380a125a61f6429b85350cfe19740dc866f01d2471c1d28b7d017614b428d846d07960cb405f40a1a18e175434d865d1b8247c40768f4f073208e40d140938a6a02243ec85370142175429a866f0da6024c9d040ed827230bc71f830706062392073c24d1a96223a05dc52d267d02a604485370a6a16cc050c3cd0c2e1c22044c089014235f418e8e5906ca02243fe8009005200ac2ea824d1b12161432a88e527460102050c69b058a46ba044c5d50c5a02840448844814314b405e869b1cb247c40fd91bd0f16085a044c69b17d235f42968d6701124abc28d4089817a00646be80090052020429b86f503f20cb408c833907bd020e004808501060204057883b223501de196825280e7001c347407185e21eb4034c10f01a100fe0ec91ae8073188434d865d0f221774151838901ce123a012c1a1071500062fb800100b201dc01f846b0566009425382b507861dcc11f85c52256101c18a85ce804b46ac3238059007e0acc25391ad01a200e48ae80250bba160c8c393910282028201cc6990566129c01f80d100b211ac8d68587230e4b1c9c88141049e03ca012c0590566129c8d6915d16fa050468880a08003016401f80010baa46ac5ff8647014e3d3c963882e8003016401f83c300b200fc23582b3094e46b401c8cfb278a050403882c3037e00bc00d8031004a02a4033824f07d2000201cc03908d646b432d91ab017219243b98aeb165e08b403485bb04760b5a01cc05900ee11ac15991ad017208b425382b501a21dcc2f8901b025600e202cc08901da46b434c82b3094e11ac01f8089017646ac323867500b2) (ReplayFast.packedGroup 6 0x470c3e2403b9b5200d422e851708da3d841dc83a9269a008400e8773047e04dc64c828d113600ec1384035804248fc01a80430a2e4d3400e92df0831010e2368f610a2e4d346d480210cbe0b4c02183c70fd61b7c932824b0125010e195803d8662395a01ad23f0a2e4d3432f85df03b200d41698050806b11b45d0809f03b2177c9a180ac8067180c5f48360803b008400e84df00b21a5a00ec52d003a1a6c30185230066006401480bd018a04640fa8273067221fa019c02108da19f434d923f0c06007432f80170bba0cac0da88790dc20e2c017c2d10fb10076010801d0d361c0409b401d803a1bd428b85230042197c1c784f711361b7c195911c803b0084236867d0d36270c301852d257a00bc00d87c10cbe21e4291801d065600d444d906322323fc408d80330221007600e8053009a158400b402f80420cac34d89c30c06148c33e846d0cbe21e429685fb257a00d4017803d0bba005a017c89b071633e48319119005e01f47c1403d8a6e372431e40358bb20b4c31e8f468067042c0b28b10805f226c83c402da75e20b2010c65f08da1a14010806d005e00cc016805509aa2372019c0e70066197c342802f08da08340369265046100ce017803300da00d434e864d0d0a0cc42d883050ff100d6350864d0d0a11b425190df0b6100ce34e869b07c20f8c9db803301be2172019c46d005e1a84932806d078e4edc34e91830d36217434f84dd0a4a23b2017c06d005a0084236865f006636a401e804b005e3d8481e84a30e6a1a842108035017203b201ac3d10d0a17842108035084e1b7c44d8093226e0c8c0b7403591660c246958b7f0dbe226c02e402f809600f40198da900da00b4010846d0cbe010c124802f016e00d44598d2b16fe1b7c44d805d0612447202ed0031e32411489e8149112d00d621388a8805f00f40218249009600cc6d4806d005a11b432f85150bbe02d422e84f710ce00d4031805d060a027c01740638662180a021c03d00961634036802d006636a432f8445008614542ef80b900a10176089805191521aa2021c0b7078e014422186df1136024c87090b72212010c7c4404b80da00b401080331b5211b4025869f0d4e177c2ec8d870946127c2ab83a9098e0cb436f911d11361a3c3ef87ab0ae61dca025c0331b5200b402585150a2e07dc210832d0b4d012e016865f1f9101161f38f60807b00f4301806d005a015201ec033005a11b401e804b0bb21cec022404b80da00b4010804b00ab03641af404b8d0a197c2b48d86808b3d84048403d806636a4036802d00421a14236865f0b7a0d7c6c38569002e214c7b08609227a108444d40338d0a11b432f80330d3e00f4108824d004200cc34f85d90bbe01b4016846d0cbe34142a286df0ee611ac02280b711362cd411090b6808b00cc2ef85d900da11b4010869f0cbe34142a2802d0dbe361c0b6837b065a108404a403d808a00cc2ec803d00960a1c2d7404b80da005a01ec06d002e0f6403680330d0a00b42ef85d90d4e0a6c06386090b7a04f419682ad016e089401e40458cbe11b4342802100da00cc34f85df0d4e0e7c6f784b3093900f60228f8c806701fc025803300aa018c02e806f08da197c4338035022a1a1401e846d09660aba037c055004200cc6c3804b0cbe159c24b857480bb0154342803308da197c24b84c48097008401980550d0a197c24b84308067015403180df00da00b4179846d094e1a841fc845907ee1274025805d00de00cc1c692ef25aa1aec1178df701ea1bfc35f82010406061c200406f8d3a020c8b68047047201bc31488a881070cc434e864d0d0a12cc8b68047060a41642da406390ce01b4010868508da12642628395089a1dbc1e380630d361a749db875910ba073c476406388da197c6c3886b06f6022202ac86700da0084342846d0cbe04e40418055011e1e741e38035042a018c030408f8d3a023c04b408380da00b423680830d42127425c864d06620d7c18493bd01b1020e04c81390d0a11b432f803d0106046201ec03d05f5026623684b51c01025e1988a97008d01fe00e807e812310844e140838a2a205203fc04d25dd01b603687011b8901b603684dd03fa1a740168021257a0cc4023830502f61a4c17a869d0d360cb41bf81b107fa1af2036c6a10c9a07f434e869b004211b432f87c3093a0ee493c804700da0cc447e83e3048a2174467921c80db11b432f83310c9a1dbc47e40618112046201ec01d0b9100b626f86852355008632a802127e200b4030802105d20b9c23684df017e380c5dc402d80c2008417486510d0a11b432f807f1ec20cd4036802d016e0262016c06d00c201fc23680211ec20ba432f86510d0a0cd40c080df005a02441738303065a0dd421386df1136421485b8f19007a4112036c06100fe11b401084b31c01018601082e905ce01b4030407f85ce025c10d8231017e131c05d813480fb061408d406d8a2a177c21a809d207a00d408c839d14450186010802d05d20b9c32a85150bbe10d404e903d006a04641d3834d080a02a2010c02d05d20b9c328806d0efa008403f803503160ed41ca808301420fb417384a709aa109c05b806111361b7c181830105fe3c6489b91232262421482290e101b601f4220814d19e9028603682e705d2008403f8035072a028403682e705d2008403f80350ca2)))) (q (q (ReplayFast.packedGroup 6 0x1fe03d8e5900ee175441c800b00d60f3403e81e10d3a071c681886480f701dc005807b00fe19d41f9407f8ce201ee2ea807700160004258807b027601f600885d5105501ee000801100f6139c2ea80770962002c295886480f7000403b800b0022175426f878e80b3129c32e855f0b62016425b4077817248fa001c11f0005002e38480690022002c97680690016000c0088ca909ca0ebc0468d2e8017175442281df0375000e33f85d500f620e400183691019000e38485d50016000c0ef80ce800701ec008807700523624001826c80f7175410390c70499000e32a8105000501ae904862c80d317540e587b0809f1a6c93f403fa38e2df423f4019803200fc1c38019009e01a40ec87e280d3006401087df0e8a001410d803f00d60bc419c8069177901ae00c80210fbe0ce401f87870c720bb42448bbc809f00fc00c80210fbe1e1c19c84cb136212ec230926301a100fe02787b10032157c1148339009e01ac0038227007e1a8428a850f0fde2f0c80386ef0ea612ea035c0210fbe1e5c3fe88831126375c5368880807f157c1148227009e086c00c868300421f7c3a286d1007e1a6c328869d00d6008419c81890fca1cb4003839304d208dc01083390fba0d1c4d989b51c9626fa027c517009e157c1148227003200843ef874504360ce4003887f0da20d7c01fc55f0cba1a0c3f7803f0cb1013e00c832100420ce43ee8cb7009e176c03d404f80421f7c3a280190abe08a4027833906421f7465b807b868a2ad455f8ac10956072c16e404f8a2e086c2af86830b0200fc3d2888908e211cc94189f9009d00fe32b82e11b56128a016c339099600843ef874504361e1c03880d10c72498c3d64019803208fc01680210fba32dc59892a1166d0066016855f003200442ea93cb014e0bf429c402d803200843f286cf000e00b45bf831d0bc608fc30e803f16564b0c15b806f8af21ec201fc31d00421f943678b7f0bc608fc003861f057a0d9434d80190a1e2fa497487b0805b00b4863823e805b00b434d855f003208a401087e50d9e001c3438341007e2cac03d806f235d01ee5468a89058e27a2037c227255e1fbc3688012807f0d0434d91af07222a2a016c03f0e110066037802d10b21a1c2728ca90abe197400384930766447c72a81d906860064186807590062432037c06f218e08fc0168b2b00ea2cec59c8b01067a0cdc02440759656192c135802080e72cac8bf85ea80df00b459580210fba32dc3f286cf000e01bc2ea85dd166208fc16e84ab25962cea037c007004200b43258b2b166e01bc11f90070abe029c039853d0bc61fb488940738d0e067c25d406f8fce1c7c3ee8cb70fca1b3c3ef878700de10ac59d406fa5ce152c8bf8379167201240c78cd4805b00840168b37002208fc3ee8cb7091a12ac598402da19a004411f80210fca1b3c003802d25f2178c30f82bd1662147c34d87df0f2e001403791af071206540f4406f87224ba45638aab0ae22c5a016c69b06ca46bc1c8870880430084003802c804301bc01084f280df01bc0038ac90d1d01be0038b1d0a461364347406584fa2cda018c7730272121c068810301ee00c400d80670942137c0ab40638dde2f0a02ec05d00c615ac00b806f00ca2cdc59884030cc21f7c16d83a90de201cc21080c1026501ce3dd855b02ce20c41698dfa80df15ac00b8007086e1f7465b8065166e2cc45d18b2e80cb0174030c22108d501762b58017000e0174030806480c715ac00b80070436018c02e80658fbe10da031c21b00c31a0c2b58017000e01743ef840300e6062426c82a100ca36a421f806080bb1eac03a8d8f2475000e8de800280b316341e782f30c0e11ec9db869308020c1c17a83f705564c54117837103fe081414080aa80ab4b0c599405380be1b62013c2d31e8e0094198879f25a2009a028c3ad04420ae431b86390aee4854211404d8da60a02025c345062d011e1b283270321011619c8bc080871a04706403d8a160cca01dc1ef0a2600ec27f8100807711cc0f7851305ee124405281a6806b147c9d1401980f6006448c8053006a00ec08e859503da4634612855f0c8e15d40688539008645dc0dc803d079a0772021c09b011a04d201ec37f03ed00ee01a85950032014c08e81ed123201ec24c83bb00761a6c322869d0bde104430a885b008d00ee08e849b0b02269a01ac035023a143c2ca8053045617749ba8be8806b0474008850f0cbe01ec1dd85810d521a7401a841102f900d634d86450c9a0d7c21d808d0b5a08941ed403395922144639402d83121a3a013c65f0a99006600c8596803f145c00f80271b524a8c28b865f006600f400f8517004e069c0f2802d0356027c2368da9003a01140a591ef016100ce8f88034805b47c4010832b0a2e197c01e91f1003a0cc41ad80c6804f47c4010803b07420074010846d004e137424c869d081e011c6c292bc804f1a7432288a7008e0db495582f710b9007e28b801f0332064c0169287004e00ca016c01f0332045408b8081004211b432f8035005a1a043d18331090a0bac1058215054a00ee2ee8372805b00d4016801f032600843ea801d0c12035c068403580420caa016c01f022a00840168329108d007e91f80350062007c016c0e505a600b200fc46d1ec200d41dc845d003e00c49af8da90042197c01d88ad0392) (q (ReplayFast.packedGroup 6 0x1a9c34f800b047e01ac59092d10ee611ac11686f1001e373c068801107063b2c191827b00263f6c0a4901d025a0be43ea801b259e00c2009c0dd00f10046353869f25a201ac11680130001003e0018001000e002c11f86a70d3e4b44035822d0ee61bc48578d8f0f521c2c00780d10022004e0e288d6802311ac1c18ecb2156096c15d8bc6801f000c0358017001e21a2005c6a70d3e002c5f483d2801f0d1456c400b8016005c5e7400b95fe002c3b9869f0d4e2fa4317400b800e2da4235800b0bce177c2f88d8f0f561f2497a8aae801711ac004c66d00060024591800b0f8e105c097400b8ab6179c00088d307fe04cc271884e801319b41108a0e800f3964001c003000e3712001d3950006121c01087df0f5615ac00b808d10d2324c0308d8e800f001c0019395090e00843ef87ab011a16e46ef83a90cc21f9436787bb09e620dc59181330fee007c004823f0026193c1ad400780064e542dc855b0cc20a4c23540038b7237149ca800709e61dcc04681d9247e000c05c823f26362c743f286cf2592018c19c80551655001e3b99395011a004411f800f1662002c38487b10006001a005d3951662004411f865d0bba371441f846b166e113c0058b14801f1dcc008823f06722f240078345272a023493787b1000607bc3668ad8801f37142ee83391792004411f865d247e002e41f9395011a07bc366931a801300843ef87ab1bbe0ea43ee8cb701be1234255805d047d001e0f78348800b385c00b806b000a19cc1bf81dc800b19cc00280eb0d7100160028e59049600ac339818d239a4cac0e186050d6e0f1431f829f0f6100160008005064e0d9418d938d269100160008007264a19cc32d80051c1a005a003c37f1b9d001634d84b302c1000e00b8003000a1a6c1c88dc4800b001c00b80030ad61a6c0058005044e00240c4802f005202cc17580328013000c05c823f0d36002c004801700061774002824107020df400a800f0212014c068400f802e00542bc808d0d1e1f9c38f87df0f0e003c016841b22fe4d9c2f68bd106722ce200ac0170012002c0018005011a1a6c2ee824107020df401685fb006e0054005800906ce001c00180190cce204429a8790803300b4245801700060e3c00582d1000a023434787df001e26c400a802d0a361e1c34d85dd04820af498983a90616178c21780850f950056007801700060e3c016851b082a001c004800b000a17ec34d85dd04820e041be836705061a1c27281431f0a419477d903320f6008c069808b0eb9003e00b80090016000c05c8005011a1a6c2ee824107020df415e802d056e1c0400e85fb03121a3c3f286cf097e382c2c88037088d001600b8003001617742c58017000a15e400182d1071e1b1c22589230ac60a02005c01700060e3c2ee800b000a0b0415384290099002e343800709e2005c001822700120e3c1bf800b004a0a046d7400b8012000c00b82270bba0d9c14082a322ee18fa004c0070d0e1064007800305a2002c35c80070a6e1f643568081001221fc40980ae801f002c003802d0d0e20a482a400b802e000c32393f1002e000c05c867b0cfa001c1c786870b1e01c424a84e4800f005c00180b9005a002c00b8003000e0014113828106ca0e3c016806d0a6e146c01c808100520052003c017000602e4016800700170064005400786ca14dc00b8003056e001c32e868709de2b2400780410071003e33f8879265610ca001c01700de000a005c8f50a75000e00588450006005c002800f0cba00b434d80350a1e1ec40f78355007608340254035800600b401a80c3019a021a01ac845002e000c002800f0cba00b434d80350f0a148c24187b10a26097201ec55f00861fb42c14035802e000c008800b000a003c32e802d0d72148c305855f007d002e00b8003002218845bf85230032182a001c7b1005a005c002800f0d3636248e38b7d00160d9400180c92666005401a8517105203fc36e4015802e00143438d11007a07443df876b0349002e00b800516fa362410d804f002a002c024403f96fa1a6c01f404f805a005c002808d16fa3624007865d0d0e0cac0da933f00d2145c07f8855009e12442368071831201f2034c687065600b400b800516fa362410d800f0cba1a6c02485a9007f120c01f8dc68097197434d81cb0a2e07b42c0857d094603ec6e34049811a2b2434787df0fce1c7c0248073047d01263a2807105c6051201ec08d1592200420d400f8f62012c00b8049000a003c32e802d0a2620fc1aa8529007a33c435a92e8809709bc0074049802e4334007c7b1011a19f400b800f00d219fc33d802d06ea06042bc81450d1a0b343d6804b166217ac03a833b00922c1203aca9315220fd423b404b811a012c19c82e3068a118c7b48abe801f19ec34680170f6215e4007403d83522d240d6403596fe0d943c583890d8a1e84074819a805b005c03b851f0d0e00f403d857910be05cc01a808d02ea344429684e9027e01fc016807480ff023403b8687006a147c29684e900fb1a1c1d7407b80ee147c34384ef00ee0474343807b00fa3fcc1958007200901f603b806680f7147c564403d8cba1a6c01e800480ef1a6c03b8873000901de9338509071e1a6c03b8bef184a16041d0940a80ef1a1c28f87fe80d701dc2ea807b1cb201ac03f80770016197403e869d0079) (ReplayFast.packedGroup 5 0x137c24682c915fd003e0058003001248fc5958aeb001e2c9459b8001098e001c32d80650022389459482090266184c279401195d600240328b2b01a2261c033811d03ae3f040e08fee801f2cdc068800308d619d4003806515fe0b94007810d00224912007cb250cda03440018001098e001c32d8e25165208243fd800f198a09dc099856d02ba155c0e881250a320d7c27584fc8023000c0008b250ad60344263898700ce047408681d70a160f0c099815b1f8a3ff413383831fd100260028009104e000c1d880098012002e00282548013000c0008017000e12c2002cdc5000a00242798007001648fc7a382d303de009c90d400b80060c9c91f4005801216340028011000608fc429846b0b7e0054193800b067e0024001858d00220014429823f08d616fc00a8327000e196c60d80131c4a007200ac28f00050026002858d002a182442983db000e000c9138003000e2edc00c8015047e004400d8009003a0e8400f8c3f18722c8c61a855d08c61c848f4401f8006000426380050b1a214c11f8011003e31dc94c8548803f08fc2ae871d18ca08f4235401d9836304c38e8c0c80130024008401b800e441c0014019802a08fc00880070006196c5c98013170a1c747128b8a802b000c00384f3220e00645c58011002a17cc235806b0ee616ec2ac8669103a065c1fa869326962e1200cc011002a000c235806b0ee616ec11d8468802b000c2c684f308d601ac3b9800704a2441c5c98c6b047610041ad8c5108c6038c5984013847e004427981d90ee606dc0f84011800a4c6a007c4630d61001691f8003002e01ac11f869b0b1a001c32d800108d616fc002852309c64de40238067023a09440088232800b001400381cb1b89001600180170b1a371400780070006196c7129367002e15e42c68003002e0944002806b047e11ac2df80d1002a08ec009907502a63b7200ac0030002131c00b806b047e2bac5c68b8705622e12009c58d04a208ec008812901c1004611d8fe4801f01ac339836503b9002e58a840d0f9900261a986af08d5001e91f80030002001c00585dd0bbe2cc461f877308d6003c2718c5100120342007c0030d3e1a9c00592d1047e17743b980070bbe11ac2e28b31044230fc141865b18ee0ce42298347216e3c6414a82990f9e43fc8848f8905523474144400b800e098a004c10f00a1001e353869f0006002c003823f25a2117a003c00b0d4e001c00b838f08bd001e005800708d6003c19d85c506722cdc5458aeb0bbe0022007c00b0d4e1a7c3b98be908bd002e235800b0d4e1a7c007823f0b8a1dcc5f484f2801f000c353869f25a213ca005c0070006))) (q (ReplayFast.packedGroup 4 0x8ac40787f90c65004e706844507c60162008c55f0cf2196c34d8e351c2e139c008889f060a119a008ce171c6a19e418084b31c19003e00380030cb638946e24009800648fc00084c7001619d400480070cb6003c3b9835920023d9c2af80a701e20ea402d91f1095e1fb40088b37164a01941048b290d3a1a2493f4011800648fc005800f0ee6001c7b3900104360ea41ac80d10002131c15f80030016003c3b980071ece016c8f883450abe029c80080f10fda2b2c0ec89b0801f3714001923f0002004426f846b001e08842b580070026005c3ed80150a32006431682d30fc5005e09383f9024649846c2822c802748fc00180010022137c235800f044215ac32d80170d420cc400983f8802f48fc0018007001e1f6c00a8519002e0df4316801988d6088411f85c50672018c85b40158006196c0038e250fb6146400b856b09aa104400a40178006373c0054015800648fc000801109be15ac116916b1a22001c3ed889901a211ac00a801706fa2a5c8e68146802f222c1c4823f052e171402f84fc802b000c91f80070fb6146423580090cb60e0c1bf822305f236bc9f7817f063e097a009c37f02c50046001800f01a20024003865b091a004471285388023002419783470256275418c89ac801f034491f80030002002459b8aeb001e) (q (ReplayFast.packedGroup 3 0x196c289937903de38945de8bc108fa10e45b44005800600240028007165e002c59b88690a3e149c9dc80d50399002e00480030016123427080011bd1002e0058aeb0d56019457f80d105ca091a005c0030012001c1ea8b1515fe107c23e8bb680130024001800b08fa48fa005c00b000e0e846e2400b88361ebc0078013008a004c279800b00221dcc00480031b9e17dc235832701a2131c0878ba70c8601441f781db03aa003460640139bca00240018e591629004600282550006373c00185f7000e000c7b380090022400402b8e5900d6003c33c865b09ce004c41c8301007a203c1db401380ae157c0098249060a) (ReplayFast.packedGroup 0 0x1419c8dc50012000c91f800109c2123406884e3000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37660 : (runProg 6 (evenMask 217) (s37660,get4 s37660 0) p37660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h68 h76 h84 h87 h90 h93 h100 h104 h111 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3979 u76 76) u84 84),Z7159,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5075 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5578 u93 93),Z1897,Z1897⟩,⟨Z2857,Z6500,Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u93 93),(R Z7466 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5190 u84 84),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2136,(R (R Z5695 u36 36) u100 100),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R (R Z6738 u28 28) u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4768 u76 76) u90 90),(R Z7683 u116 116),(R u65 Z427 65)⟩,⟨Z1369,(R (R Z5329 u90 90) u93 93),Z1369,Z1369⟩,⟨(R u111 Z2336 111),(R Z6004 u68 68),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3425,(R Z6848 u68 68),Z3425,Z3425⟩⟩,⟨⟨Z652,(R Z4937 u90 90),Z652,Z652⟩,⟨Z1640,(R Z5439 u117 117),Z1640,Z1640⟩,⟨Z2605,Z6236,Z2605,Z2605⟩,⟨Z3692,(R Z6995 u28 28),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4124 u84 84),Z7219,(R u65 Z24 65)⟩,⟨Z879,(R (R Z5105 u84 84) u93 93),Z879,Z879⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5597 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6562 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4464,(R Z7512 u28 28),Z294⟩,⟨(R Z1124 u94 94),(R Z5207 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,(R Z5728 u117 117),Z2186,Z2186⟩,⟨(R u126 Z3198 126),(R (R Z6762 u68 68) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4818 u76 76) u93 93),(R (R Z7768 u28 28) u116 116),(R Z491 u90 90)⟩,⟨Z1391,(R Z5350 u90 90),Z1391,Z1391⟩,⟨(R u111 Z2432 111),Z6052,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩,⟨⟨Z693,(R (R Z4954 u36 36) u100 100),Z693,Z693⟩,⟨(R u65 Z1701 65),Z5485,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6300,Z2655,Z2655⟩,⟨Z3759,(R Z7051 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4188 u84 84),(R Z7278 u104 104),(R u1 Z40 1)⟩,⟨Z940,(R (R (R Z5130 u36 36) u84 84) u100 100),Z940,Z940⟩,⟨(R u7 Z1990 7),(R (R Z5660 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R Z6636 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,Z7577,(R u71 Z320 71)⟩,⟨Z1193,(R Z5232 u93 93),Z1193,Z1193⟩,⟨(R u111 Z2232 111),(R Z5828 u117 117),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3320,(R (R Z6796 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z543 u76 76),(R Z4857 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5370 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u111 Z2452 111),Z6104,(R u111 Z2452 111),(R u111 Z2452 111)⟩,⟨Z3550,Z6904,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4979 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1758,Z1758⟩,⟨Z2675,Z6360,Z2675,Z2675⟩,⟨Z3808,(R Z7072 u28 28),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4288 u90 90),Z7325,(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,(R (R Z5168 u84 84) u117 117),Z982,Z982⟩,⟨(R u57 Z2086 57),(R (R Z5678 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3019 57),(R Z6717 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4728,(R (R Z7625 u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1235,Z5278,Z1235,Z1235⟩,⟨Z2274,(R Z5871 u117 117),Z2274,Z2274⟩,⟨Z3372,(R Z6818 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z605,(R Z4904 u84 84),Z605,Z605⟩,⟨Z1579,(R Z5410 u90 90),Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z6168,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,(R Z6936 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z782,Z5016,Z782,Z782⟩,⟨Z1805,(R (R Z5547 u93 93) u117 117),Z1805,Z1805⟩,⟨(R Z2821 u117 117),Z6428,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3860,Z7098,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4004 u36 36) u76 76) u100 100),Z7188,(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1918 u117 117),(R (R Z5583 u93 93) u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2873 u87 87) u117 117),Z6520,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨Z267,(R Z4402 u93 93),Z7489,Z267⟩,⟨Z1079,(R Z5195 u90 90),Z1079,Z1079⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5699 u36 36) u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6743 u68 68) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z440,(R Z4783 u76 76),(R (R Z7725 u104 104) u116 116),Z440⟩,⟨Z1375,(R (R Z5334 u90 90) u93 93),Z1375,Z1375⟩,⟨(R u126 Z2380 126),(R (R Z6024 u68 68) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3439,(R Z6852 u68 68),Z3439,Z3439⟩⟩,⟨⟨Z657,(R Z4941 u90 90),Z657,Z657⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5445 u36 36) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2611,Z6252,Z2611,Z2611⟩,⟨Z3710,(R (R Z7029 u104 104) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R Z7225 u116 116),(R u65 Z28 65)⟩,⟨Z909,(R (R Z5110 u84 84) u93 93),Z909,Z909⟩,⟨Z1968,Z5631,Z1968,Z1968⟩,⟨(R (R Z2928 u104 104) u128 128),Z6576,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z298,(R (R Z4476 u36 36) u100 100),Z7518,Z298⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5759,Z2198,Z2198⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6771 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z500,(R Z4829 u76 76),(R (R Z7810 u104 104) u116 116),Z500⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5355 u36 36) u90 90) u100 100),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2437 111),(R Z6064 u28 28),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨(R Z702 u94 94),Z4965,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R Z5505 u117 117),Z1712,Z1712⟩,⟨Z2659,(R Z6312 u28 28),Z2659,Z2659⟩,⟨Z3775,Z7055,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4232,Z7289,(R u1 Z44 1)⟩,⟨Z958,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),Z958,Z958⟩,⟨(R u111 (R u71 Z2018 71) 111),(R (R Z5664 u36 36) u100 100),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2956 121),Z6660,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4644,Z7584,(R u71 Z327 71)⟩,⟨Z1203,Z5245,Z1203,Z1203⟩,⟨Z2243,Z5836,Z2243,Z2243⟩,⟨Z3327,(R Z6802 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z548,(R Z4866 u76 76),Z548,Z548⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5376 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6120,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3569,Z6911,Z3569,Z3569⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4993 u36 36) u100 100),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R Z1762 u100 100),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2684,Z6376,Z2684,Z2684⟩,⟨Z3827,Z7076,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4300 u90 90) u117 117),(R Z7393 u116 116),Z155⟩,⟨(R Z994 u28 28),(R Z5176 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u57 Z2099 57),(R (R Z5682 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3029 57),(R Z6722 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4739 u36 36) u76 76) u100 100),(R Z7638 u104 104),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5313 u90 90) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2291 u76 76),(R Z5964 u68 68),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3378,(R Z6822 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R (R Z4909 u36 36) u84 84) u100 100),Z618,Z618⟩,⟨Z1598,(R (R (R Z5419 u36 36) u93 93) u100 100),Z1598,Z1598⟩,⟨(R Z2556 u117 117),Z6184,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z6942,Z3647,Z3647⟩⟩,⟨⟨Z794,(R (R Z5057 u84 84) u90 90),Z794,Z794⟩,⟨(R Z1815 u100 100),(R Z5561 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2828,Z6448,Z2828,Z2828⟩,⟨Z3866,Z7120,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,Z7198,(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z5088 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u117 117),(R (R Z5589 u36 36) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6536 u28 28),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨Z285,(R (R Z4406 u93 93) u117 117),Z7494,Z285⟩,⟨Z1105,(R Z5199 u90 90),Z1105,Z1105⟩,⟨Z2166,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2166,Z2166⟩,⟨Z3107,(R Z6750 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z459,(R (R Z4793 u76 76) u90 90),(R (R Z7739 u28 28) u116 116),Z459⟩,⟨Z1379,(R (R Z5338 u90 90) u93 93),Z1379,Z1379⟩,⟨(R u126 Z2388 126),Z6036,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R (R Z6858 u68 68) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u30 Z669 30),(R Z4945 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u1 Z1666 1),(R (R Z5449 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,Z6264,Z2619,Z2619⟩,⟨Z3718,Z7038,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4144 u36 36) u84 84) u100 100),(R Z7251 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5114 u84 84) u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1973 u104 104),(R Z5649 u117 117),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6596 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4496 u36 36) u100 100),Z7535,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),(R Z5224 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2219,Z5777,Z2219,Z2219⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6780 u68 68),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z517,(R (R (R Z4840 u36 36) u76 76) u100 100),(R (R Z7825 u104 104) u116 116),Z517⟩,⟨(R u30 Z1450 30),(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u111 Z2441 111),Z6076,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3519,Z6893,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z4969 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1734 u36 36),(R Z5513 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2663 u116 116),Z6328,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3782,Z7061,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4256 u90 90),(R Z7297 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R Z5144 u84 84) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2960 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R Z4696 u117 117),(R (R Z7595 u28 28) u116 116),Z334⟩,⟨Z1222,(R (R Z5253 u36 36) u100 100),Z1222,Z1222⟩,⟨Z2249,Z5855,Z2249,Z2249⟩,⟨Z3337,(R Z6807 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z555,(R Z4883 u76 76),Z555,Z555⟩,⟨Z1557,(R Z5383 u90 90),Z1557,Z1557⟩,⟨(R u111 Z2484 111),(R Z6132 u28 28),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3579,Z6920,Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z4999 u36 36) u100 100),Z758,Z758⟩,⟨Z1779,(R Z5532 u93 93),Z1779,Z1779⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6396 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3833,Z7084,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4316 u93 93),Z7412,(R Z164 u36 36)⟩,⟨Z1038,(R Z5182 u84 84),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R (R Z5686 u36 36) u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),(R (R Z6726 u68 68) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7648 u28 28),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5319 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,(R Z5976 u68 68),Z2295,Z2295⟩,⟨Z3385,(R Z6830 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z625,(R Z4915 u84 84),Z625,Z625⟩,⟨(R Z1604 u87 87),(R Z5424 u93 93),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2576,(R Z6196 u28 28),Z2576,Z2576⟩,⟨Z3663,(R Z6957 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z804,(R (R (R Z5061 u36 36) u84 84) u100 100),Z804,Z804⟩,⟨Z1874,(R Z5566 u93 93),Z1874,Z1874⟩,⟨Z2834,Z6460,Z2834,Z2834⟩,⟨Z3881,(R (R Z7132 u28 28) u104 104),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4104,Z7204,(R u65 Z20 65)⟩,⟨Z859,(R Z5101 u84 84),Z859,Z859⟩,⟨Z1928,(R (R Z5593 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2888,(R Z6548 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z290,(R Z4416 u93 93),Z7501,Z290⟩,⟨Z1115,(R Z5203 u90 90),Z1115,Z1115⟩,⟨Z2177,(R (R Z5707 u36 36) u100 100),Z2177,Z2177⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6755 u68 68),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4801 u36 36) u76 76) u100 100),(R (R Z7754 u28 28) u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨Z1386,(R Z5342 u90 90),Z1386,Z1386⟩,⟨(R u126 Z2394 126),Z6044,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,(R (R (R Z6876 u68 68) u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z4949 u90 90),Z683,Z683⟩,⟨(R u65 Z1694 65),(R (R Z5453 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z6288 u116 116),Z2634,Z2634⟩,⟨Z3737,(R Z7043 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u84 84),Z7261,(R u1 Z36 1)⟩,⟨Z921,(R Z5124 u84 84),Z921,Z921⟩,⟨Z1977,(R (R Z5655 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R Z6612 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4512 u36 36) u100 100),(R Z7562 u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R Z5228 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2224,Z5801,Z2224,Z2224⟩,⟨(R Z3259 u128 128),(R (R Z6791 u68 68) u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z535,(R (R (R Z4846 u36 36) u76 76) u100 100),(R Z7838 u116 116),Z535⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5363 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2448 111),(R Z6084 u104 104),(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨Z3545,Z6897,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z4973 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R Z5520 u93 93),Z1746,Z1746⟩,⟨Z2668,(R Z6344 u116 116),Z2668,Z2668⟩,⟨Z3799,Z7068,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R Z4268 u36 36) u90 90) u100 100),Z7303,(R Z87 u68 68)⟩,⟨Z974,(R Z5150 u84 84),Z974,Z974⟩,⟨Z2054,(R (R Z5672 u36 36) u100 100),Z2054,Z2054⟩,⟨(R u121 Z2964 121),(R Z6712 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4712 u117 117),Z7612,(R u7 Z338 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5257 u36 36) u100 100),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2258,Z5866,Z2258,Z2258⟩,⟨Z3353,(R Z6812 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z564,(R (R Z4899 u76 76) u117 117),Z564,Z564⟩,⟨Z1569,(R Z5401 u90 90),Z1569,Z1569⟩,⟨(R u57 Z2509 57),Z6144,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z6926,Z3611,Z3611⟩⟩,⟨⟨Z773,Z5007,Z773,Z773⟩,⟨(R Z1790 u36 36),(R Z5541 u93 93),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2813 126),(R Z6412 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,Z7091,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R (R Z7448 u28 28) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5186 u84 84),Z1049,Z1049⟩,⟨(R u121 Z2125 121),(R (R Z5690 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3048 121),(R Z6734 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4762 u76 76) u84 84),Z7669,(R u65 Z418 65)⟩,⟨Z1359,(R (R Z5323 u90 90) u117 117),Z1359,Z1359⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5990 u28 28) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3413,(R (R Z6842 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z647,Z4926,Z647,Z647⟩,⟨(R u30 Z1609 30),(R Z5430 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6216 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3677,(R Z6980 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z808,(R (R Z5069 u84 84) u117 117),Z808,Z808⟩,⟨Z1888,(R (R Z5573 u93 93) u117 117),Z1888,Z1888⟩,⟨Z2842,Z6480,Z2842,Z2842⟩,⟨Z3885,Z7146,Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3986 u76 76) u90 90),(R (R Z7165 u104 104) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,(R Z5579 u93 93),Z1898,Z1898⟩,⟨Z2859,Z6508,Z2859,Z2859⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4388 u93 93),(R Z7477 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5191 u84 84),Z1076,Z1076⟩,⟨Z2140,(R (R Z5696 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u121 Z3059 121),(R Z6739 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4772 u36 36) u76 76) u100 100),(R Z7693 u28 28),(R u65 Z428 65)⟩,⟨Z1370,(R (R Z5330 u90 90) u93 93),Z1370,Z1370⟩,⟨Z2339,(R Z6008 u68 68),Z2339,Z2339⟩,⟨Z3427,(R Z6849 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R Z4938 u90 90) u93 93),Z653,Z653⟩,⟨Z1649,Z5442,Z1649,Z1649⟩,⟨(R Z2607 u116 116),Z6240,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3696,(R (R Z6996 u28 28) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4125 u84 84) u90 90),Z7220,(R u65 Z25 65)⟩,⟨Z882,(R (R Z5107 u84 84) u93 93),Z882,Z882⟩,⟨(R (R Z1950 u46 46) u54 54),Z5627,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2908,(R (R Z6564 u28 28) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z295,(R (R Z4472 u36 36) u100 100),Z7513,Z295⟩,⟨(R Z1126 u94 94),(R Z5208 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z5729,Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R Z6764 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4819 u76 76) u93 93),(R (R Z7789 u104 104) u116 116),(R (R Z492 u76 76) u90 90)⟩,⟨Z1392,(R (R (R Z5352 u36 36) u90 90) u100 100),Z1392,Z1392⟩,⟨(R u111 Z2433 111),Z6056,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3500,Z6886,Z3500,Z3500⟩⟩,⟨⟨Z696,Z4956,Z696,Z696⟩,⟨(R u65 Z1703 65),Z5487,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,Z6304,Z2656,Z2656⟩,⟨Z3760,Z7052,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4192 u90 90),Z7279,(R u1 Z41 1)⟩,⟨Z941,(R (R (R Z5131 u36 36) u84 84) u100 100),Z941,Z941⟩,⟨(R u7 Z1993 7),(R (R Z5661 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6648 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4616,(R Z7578 u28 28),(R u71 Z322 71)⟩,⟨Z1195,(R Z5234 u93 93),Z1195,Z1195⟩,⟨(R u111 Z2233 111),Z5829,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3321,(R Z6797 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z544 u76 76),(R Z4862 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5372 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u111 Z2453 111),Z6108,(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3551,Z6905,Z3551,Z3551⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),Z4989,(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R Z1759 u100 100),(R (R (R Z5525 u36 36) u93 93) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2677,(R Z6362 u28 28),Z2677,Z2677⟩,⟨Z3823,Z7073,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4292 u90 90),(R (R Z7357 u28 28) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R Z5169 u84 84),Z983,Z983⟩,⟨(R u57 Z2089 57),(R (R Z5679 u36 36) u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6718 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4732,(R Z7628 u116 116),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),Z5280,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z5872,Z2280,Z2280⟩,⟨Z3373,(R (R Z6819 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨Z606,(R (R Z4905 u84 84) u90 90),Z606,Z606⟩,⟨Z1585,(R (R Z5414 u90 90) u117 117),Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6172,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z6937,Z3642,Z3642⟩⟩,⟨⟨Z783,Z5019,Z783,Z783⟩,⟨Z1808,(R Z5548 u93 93),Z1808,Z1808⟩,⟨Z2825,(R Z6432 u104 104),Z2825,Z2825⟩,⟨Z3861,Z7103,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4012 u76 76),Z7189,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5085 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5585 u93 93),Z1919,Z1919⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6528 u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z268,(R Z4403 u93 93),Z7490,Z268⟩,⟨Z1082,(R (R (R Z5196 u36 36) u90 90) u100 100),Z1082,Z1082⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5700 u36 36) u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6744 u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4784 u76 76) u90 90),(R Z7728 u116 116),Z452⟩,⟨Z1376,(R (R Z5335 u90 90) u93 93),Z1376,Z1376⟩,⟨(R u126 Z2382 126),(R Z6028 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R (R Z6854 u68 68) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u30 Z658 30),(R Z4942 u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5446 u36 36) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2612 u116 116),(R Z6254 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3713,(R Z7032 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4132 u84 84),Z7227,(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1969,(R Z5643 u117 117),Z1969,Z1969⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6580,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4478 u36 36) u100 100),(R Z7520 u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z5221,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2212 u47 47),Z5768,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3211,(R Z6772 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z503,(R (R Z4834 u76 76) u117 117),(R Z7813 u116 116),Z503⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5356 u36 36) u90 90) u100 100),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2438 111),Z6068,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨(R Z703 u94 94),(R Z4966 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1718,Z5507,Z1718,Z1718⟩,⟨(R Z2660 u116 116),Z6316,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3776,Z7056,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4240 u117 117),Z7293,(R u1 Z45 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5135 u36 36) u84 84) u100 100),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2019 71),(R (R Z5665 u36 36) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6668 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4680 u117 117),(R Z7586 u116 116),(R u71 Z329 71)⟩,⟨Z1205,(R (R Z5248 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2245,Z5841,Z2245,Z2245⟩,⟨Z3328,(R (R Z6804 u68 68) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z550,(R (R Z4872 u76 76) u117 117),Z550,Z550⟩,⟨Z1553,(R Z5377 u90 90),Z1553,Z1553⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6124,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3570,(R Z6912 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4994 u36 36) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,(R (R (R Z5529 u36 36) u93 93) u100 100),Z1763,Z1763⟩,⟨(R Z2689 u36 36),Z6380,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3828,Z7078,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z158,(R Z4304 u90 90),Z7398,Z158⟩,⟨Z1023,(R Z5178 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2102 57),(R (R (R Z5683 u36 36) u100 100) u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3030 57),(R Z6723 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4745 u76 76),Z7639,(R u71 Z368 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5315 u36 36) u90 90) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5968 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3380,(R Z6823 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z620,(R Z4910 u84 84),Z620,Z620⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5420 u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2560,Z6188,Z2560,Z2560⟩,⟨Z3649,(R Z6944 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z798,(R Z5058 u84 84),Z798,Z798⟩,⟨(R Z1816 u100 100),(R (R Z5562 u93 93) u117 117),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2829,Z6452,Z2829,Z2829⟩,⟨Z3868,Z7124,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4068 u93 93),(R Z7200 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z5089 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R (R Z5590 u36 36) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,(R Z6538 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z287,(R (R Z4408 u93 93) u117 117),Z7497,Z287⟩,⟨Z1108,(R Z5200 u90 90),Z1108,Z1108⟩,⟨Z2171,(R (R (R Z5704 u36 36) u100 100) u117 117),Z2171,Z2171⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6751 u68 68),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z461,(R (R Z4794 u76 76) u90 90),(R Z7740 u28 28),Z461⟩,⟨Z1381,(R (R Z5339 u90 90) u93 93),Z1381,Z1381⟩,⟨(R u126 Z2390 126),Z6038,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3469,(R Z6863 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z679,(R Z4946 u90 90),Z679,Z679⟩,⟨(R u1 Z1672 1),(R (R (R Z5450 u36 36) u100 100) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2620,Z6268,Z2620,Z2620⟩,⟨Z3719,Z7040,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4168 u84 84),(R Z7253 u28 28),(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R (R (R Z5115 u36 36) u84 84) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u104 104),Z5651,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4504 u36 36) u100 100),Z7542,(R u7 Z311 7)⟩,⟨(R u7 Z1143 7),(R Z5225 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u111 Z2220 111),Z5787,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u111 Z3254 111),(R Z6782 u68 68),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z518,(R (R (R Z4842 u36 36) u76 76) u100 100),(R Z7828 u116 116),Z518⟩,⟨(R u30 Z1455 30),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u111 Z2443 111),Z6078,(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3521,Z6894,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),(R Z4970 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1735 u36 36),(R Z5516 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2664 u116 116),(R Z6330 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3784,Z7062,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4260 u90 90) u93 93),Z7298,(R u65 Z69 65)⟩,⟨(R Z969 u87 87),(R Z5145 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2044,(R (R Z5669 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u121 Z2961 121),(R Z6688 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4700,Z7601,(R u7 Z335 7)⟩,⟨Z1223,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1223,Z1223⟩,⟨Z2252,Z5860,Z2252,Z2252⟩,⟨Z3341,(R (R Z6808 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨Z557,(R (R Z4885 u76 76) u117 117),Z557,Z557⟩,⟨Z1560,(R Z5394 u90 90),Z1560,Z1560⟩,⟨(R u111 Z2487 111),Z6136,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3608,(R Z6922 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z762,(R (R Z5000 u36 36) u100 100),Z762,Z762⟩,⟨(R Z1787 u36 36),(R Z5536 u93 93),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6400,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,Z7087,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4352,Z7419,(R Z166 u36 36)⟩,⟨Z1044,(R (R Z5183 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z5687 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3045 121),(R Z6731 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4754 u76 76) u84 84) u93 93),(R (R Z7650 u28 28) u116 116),(R u1 Z392 1)⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z5980 u68 68),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3386,(R Z6832 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z4921 u90 90),Z629,Z629⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5426 u93 93),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6200,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3665,Z6964,Z3665,Z3665⟩⟩,⟨⟨(R Z805 u76 76),(R Z5064 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1876,(R (R Z5568 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2836,Z6468,Z2836,Z2836⟩,⟨Z3882,(R Z7133 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,Z7211,(R u65 Z21 65)⟩,⟨Z864,(R (R Z5102 u84 84) u93 93),Z864,Z864⟩,⟨Z1931,(R (R (R Z5594 u36 36) u100 100) u117 117),Z1931,Z1931⟩,⟨Z2897,(R (R Z6550 u28 28) u104 104),Z2897,Z2897⟩⟩,⟨⟨Z291,(R Z4420 u93 93),Z7503,Z291⟩,⟨Z1118,(R (R Z5204 u90 90) u117 117),Z1118,Z1118⟩,⟨Z2180,Z5714,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6757 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4803 u76 76),(R (R Z7757 u28 28) u116 116),(R Z488 u76 76)⟩,⟨Z1388,(R Z5344 u90 90),Z1388,Z1388⟩,⟨Z2396,Z6046,Z2396,Z2396⟩,⟨Z3473,(R (R Z6879 u68 68) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z687,(R Z4950 u90 90),Z687,Z687⟩,⟨(R u65 Z1695 65),Z5463,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,Z6292,Z2635,Z2635⟩,⟨Z3738,Z7044,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4176 u84 84) u117 117),Z7266,(R u1 Z37 1)⟩,⟨Z926,(R Z5126 u84 84),Z926,Z926⟩,⟨(R u7 Z1981 7),(R (R Z5656 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6614,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4524,(R Z7566 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u111 Z2226 111),Z5818,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3317,(R Z6793 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z538,(R (R (R Z4847 u36 36) u76 76) u100 100),(R (R Z7844 u104 104) u116 116),Z538⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5364 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u111 Z2449 111),(R Z6094 u116 116),(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3546,(R Z6899 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4975 u93 93) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1755,Z1755⟩,⟨Z2670,Z6348,Z2670,Z2670⟩,⟨Z3803,Z7069,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4272 u90 90),Z7308,(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨(R Z2055 u36 36),(R (R Z5673 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6713 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4716 u117 117),(R Z7613 u104 104),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5268,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2261,Z5867,Z2261,Z2261⟩,⟨Z3355,(R Z6814 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4900 u76 76) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1574,(R Z5406 u90 90),Z1574,Z1574⟩,⟨(R u57 Z2512 57),Z6148,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z6928,Z3613,Z3613⟩⟩,⟨⟨Z777,(R Z5008 u117 117),Z777,Z777⟩,⟨Z1791,(R Z5542 u93 93),Z1791,Z1791⟩,⟨(R u126 Z2815 126),Z6416,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R Z7093 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4372 u93 93),(R Z7449 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5187 u84 84) u117 117),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2126 121),(R (R Z5691 u36 36) u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),(R Z6735 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4764 u76 76) u84 84) u117 117),Z7672,(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5324 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2325 111),(R (R Z5992 u28 28) u68 68),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3415,(R (R Z6844 u28 28) u68 68),Z3415,Z3415⟩⟩,⟨⟨(R Z649 u93 93),Z4927,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1614,(R (R Z5431 u36 36) u100 100),Z1614,Z1614⟩,⟨Z2592,Z6220,Z2592,Z2592⟩,⟨Z3689,Z6988,Z3689,Z3689⟩⟩,⟨⟨(R Z809 u76 76),(R Z5072 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1893,(R Z5574 u93 93),Z1893,Z1893⟩,⟨Z2848,(R Z6488 u116 116),Z2848,Z2848⟩,⟨Z3886,(R Z7147 u104 104),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3988 u76 76) u90 90),(R Z7168 u116 116),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5077 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z5580 u93 93),Z1902,Z1902⟩,⟨Z2868,Z6512,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R (R Z7481 u104 104) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5193 u90 90),Z1077,Z1077⟩,⟨Z2151,(R (R Z5697 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u121 Z3060 121),(R Z6741 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4774 u76 76),(R (R Z7695 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1372,(R (R Z5331 u90 90) u93 93),Z1372,Z1372⟩,⟨Z2346,(R (R Z6012 u68 68) u104 104),Z2346,Z2346⟩,⟨Z3428,(R Z6850 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4939 u90 90),Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5443 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2608 u116 116),Z6244,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3707,(R Z6997 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4127 u84 84) u90 90),(R Z7222 u104 104),(R u65 Z26 65)⟩,⟨Z885,(R (R Z5108 u84 84) u93 93),Z885,Z885⟩,⟨Z1956,(R Z5628 u117 117),Z1956,Z1956⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6568 u28 28),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z296,(R (R Z4473 u36 36) u100 100),Z7515,Z296⟩,⟨(R Z1127 u94 94),(R (R Z5210 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z5731,Z2188,Z2188⟩,⟨(R u126 Z3205 126),(R Z6765 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z493,(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z7792 u116 116),Z493⟩,⟨Z1393,(R (R (R Z5353 u36 36) u90 90) u100 100),Z1393,Z1393⟩,⟨(R u111 Z2434 111),Z6060,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),Z4958,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),Z5500,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2657,Z6308,Z2657,Z2657⟩,⟨Z3762,Z7053,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4200 u93 93),(R (R Z7285 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z942,(R (R (R Z5132 u36 36) u84 84) u100 100),Z942,Z942⟩,⟨(R u7 Z1996 7),(R (R Z5662 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6652,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),Z7579,(R u71 Z324 71)⟩,⟨Z1197,(R (R Z5235 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2239,Z5831,Z2239,Z2239⟩,⟨Z3322,(R Z6799 u68 68),Z3322,Z3322⟩⟩,⟨⟨Z545,(R Z4863 u76 76),Z545,Z545⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5373 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2454,Z6112,Z2454,Z2454⟩,⟨Z3564,Z6906,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4991 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2679,(R Z6364 u28 28),Z2679,Z2679⟩,⟨Z3824,Z7074,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4295 u90 90),(R Z7358 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,(R Z5170 u84 84),Z986,Z986⟩,⟨(R u57 Z2093 57),(R (R Z5680 u36 36) u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3021 57),(R Z6719 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4734 u76 76),(R Z7632 u116 116),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z5284,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u100 100),(R Z5956 u68 68),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3375,(R Z6820 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R Z4907 u84 84) u93 93),Z609,Z609⟩,⟨Z1586,(R Z5416 u90 90),Z1586,Z1586⟩,⟨(R u121 Z2547 121),Z6176,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z6939,Z3644,Z3644⟩⟩,⟨⟨Z787,Z5034,Z787,Z787⟩,⟨(R Z1813 u100 100),(R Z5550 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2826,Z6436,Z2826,Z2826⟩,⟨Z3862,(R Z7105 u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4032 u76 76),Z7191,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5086 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R Z5587 u36 36) u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u87 87) u117 117),Z6532,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩⟩,⟨⟨Z269,(R Z4404 u93 93),(R Z7491 u28 28),Z269⟩,⟨Z1088,(R Z5197 u90 90),Z1088,Z1088⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5701 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6746 u68 68) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R Z7735 u28 28),Z453⟩,⟨Z1377,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1377,Z1377⟩,⟨(R u126 Z2384 126),Z6030,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R Z6855 u68 68),Z3445,Z3445⟩⟩,⟨⟨Z663,(R Z4943 u90 90),Z663,Z663⟩,⟨Z1659,(R (R Z5447 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2613,(R Z6256 u28 28),Z2613,Z2613⟩,⟨Z3715,(R Z7036 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4136 u84 84) u93 93),Z7234,(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5112 u84 84) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1971 u104 104),Z5644,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6584 u104 104),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4484 u36 36) u100 100),(R Z7527 u28 28),(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R Z5222 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u111 Z2216 111),Z5771,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6773 u68 68),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z514,(R (R (R Z4838 u36 36) u76 76) u100 100),(R Z7817 u116 116),Z514⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5357 u36 36) u90 90) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u111 Z2439 111),Z6070,(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3512,(R Z6891 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4967 u36 36) u93 93) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1729,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1729,Z1729⟩,⟨(R Z2661 u116 116),Z6318,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3778,(R Z7058 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4244,Z7294,(R u65 Z66 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5136 u36 36) u84 84) u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R (R Z5666 u36 36) u100 100),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2958 121),Z6672,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4688,(R Z7591 u28 28),(R u71 Z331 71)⟩,⟨Z1206,(R (R Z5250 u36 36) u100 100),Z1206,Z1206⟩,⟨Z2246,(R Z5847 u117 117),Z2246,Z2246⟩,⟨Z3333,(R Z6805 u68 68),Z3333,Z3333⟩⟩,⟨⟨Z551,(R Z4875 u76 76),Z551,Z551⟩,⟨Z1554,(R Z5379 u90 90),Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),Z6128,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3572,Z6918,Z3572,Z3572⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4995 u36 36) u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R Z1764 u100 100),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,(R Z6382 u104 104),Z2735,Z2735⟩,⟨Z3829,(R Z7080 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z162,(R Z4306 u90 90),Z7407,Z162⟩,⟨Z1027,(R Z5180 u84 84),Z1027,Z1027⟩,⟨(R u121 Z2112 121),(R (R Z5684 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3031 57),(R Z6724 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4746 u76 76),(R Z7641 u116 116),(R (R Z386 u68 68) u104 104)⟩,⟨(R u30 Z1294 30),(R Z5316 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5970 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3382,(R Z6825 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z621,(R Z4911 u84 84),Z621,Z621⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5421 u93 93),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2563,Z6192,Z2563,Z2563⟩,⟨Z3651,Z6948,Z3651,Z3651⟩⟩,⟨⟨Z799,(R (R Z5059 u84 84) u93 93),Z799,Z799⟩,⟨Z1817,(R Z5563 u93 93),Z1817,Z1817⟩,⟨Z2830,(R Z6454 u28 28),Z2830,Z2830⟩,⟨Z3875,(R Z7126 u116 116),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4076 u36 36) u100 100),Z7202,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R (R Z5591 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2884,(R Z6542 u28 28),Z2884,Z2884⟩⟩,⟨⟨Z288,(R Z4412 u93 93),(R Z7499 u116 116),Z288⟩,⟨Z1109,(R Z5201 u90 90),Z1109,Z1109⟩,⟨Z2173,(R (R Z5705 u36 36) u100 100),Z2173,Z2173⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6753 u68 68),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z473,(R (R (R Z4795 u76 76) u90 90) u117 117),(R Z7742 u28 28),Z473⟩,⟨Z1384,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6040,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R Z6868 u68 68),Z3470,Z3470⟩⟩,⟨⟨Z680,(R Z4947 u90 90),Z680,Z680⟩,⟨(R u65 Z1689 65),(R (R Z5451 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6272,Z2623,Z2623⟩,⟨Z3733,Z7041,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4170 u84 84),(R (R Z7255 u28 28) u116 116),(R u65 Z34 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1975,(R (R Z5653 u36 36) u100 100),Z1975,Z1975⟩,⟨(R u57 Z2945 57),Z6604,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4508 u36 36) u100 100),(R Z7555 u116 116),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R Z5226 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u111 Z2222 111),(R Z5798 u117 117),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u111 Z3256 111),(R (R Z6783 u28 28) u68 68),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z519,(R (R (R Z4843 u36 36) u76 76) u100 100),(R Z7832 u116 116),Z519⟩,⟨Z1461,(R (R (R Z5361 u36 36) u90 90) u100 100),Z1461,Z1461⟩,⟨(R u111 Z2444 111),Z6080,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3522,Z6895,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R Z4971 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,(R (R Z5517 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2665,(R Z6332 u104 104),Z2665,Z2665⟩,⟨Z3787,(R Z7063 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4264 u90 90),Z7300,(R u65 Z70 65)⟩,⟨Z971,(R Z5146 u84 84),Z971,Z971⟩,⟨(R Z2052 u36 36),(R (R Z5670 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2962 121),(R Z6696 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4704,(R Z7603 u116 116),(R u7 Z336 7)⟩,⟨Z1224,(R (R Z5255 u36 36) u100 100),Z1224,Z1224⟩,⟨Z2254,(R Z5863 u117 117),Z2254,Z2254⟩,⟨Z3351,(R Z6809 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z559,(R Z4888 u76 76),Z559,Z559⟩,⟨Z1564,(R Z5395 u90 90),Z1564,Z1564⟩,⟨(R (R Z2506 u104 104) u128 128),Z6138,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3609,Z6923,Z3609,Z3609⟩⟩,⟨⟨Z770,(R (R Z5001 u36 36) u100 100),Z770,Z770⟩,⟨(R Z1788 u36 36),(R Z5537 u93 93),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z6404,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,Z7088,Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z194,(R Z4356 u117 117),(R Z7421 u116 116),Z194⟩,⟨Z1046,(R Z5184 u84 84),Z1046,Z1046⟩,⟨(R u121 Z2121 121),(R (R Z5688 u36 36) u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3046 121),(R Z6732 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4755 u76 76) u84 84),Z7661,(R u1 Z398 1)⟩,⟨Z1352,(R Z5321 u90 90),Z1352,Z1352⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5984 u68 68),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3388,(R Z6835 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z632,(R Z4923 u93 93),Z632,Z632⟩,⟨Z1606,(R (R Z5427 u93 93) u117 117),Z1606,Z1606⟩,⟨(R (R Z2582 u54 54) u58 58),Z6208,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3668,Z6976,Z3668,Z3668⟩⟩,⟨⟨(R Z806 u76 76),(R Z5065 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1879,(R Z5569 u93 93),Z1879,Z1879⟩,⟨Z2837,Z6472,Z2837,Z2837⟩,⟨Z3883,(R (R Z7135 u28 28) u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4121 u84 84),(R Z7213 u116 116),(R u65 Z22 65)⟩,⟨Z875,(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),Z875,Z875⟩,⟨Z1937,(R (R Z5595 u36 36) u100 100),Z1937,Z1937⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z6552 u28 28) u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z292,Z4448,Z7508,Z292⟩,⟨Z1121,(R Z5205 u90 90),Z1121,Z1121⟩,⟨Z2183,Z5717,Z2183,Z2183⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6758 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z489 u76 76) u90 90)⟩,⟨Z1389,(R (R Z5348 u90 90) u117 117),Z1389,Z1389⟩,⟨(R u111 Z2428 111),Z6048,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3488,(R (R Z6883 u68 68) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z689,(R Z4952 u93 93),Z689,Z689⟩,⟨(R u65 Z1698 65),Z5470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,Z6294,Z2651,Z2651⟩,⟨Z3739,Z7047,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4180 u84 84),(R Z7267 u104 104),(R u1 Z38 1)⟩,⟨Z935,(R (R (R Z5127 u36 36) u84 84) u100 100),Z935,Z935⟩,⟨(R u7 Z1984 7),(R (R Z5658 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z6628,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4548,Z7570,(R u71 Z318 71)⟩,⟨Z1182,(R Z5230 u93 93),Z1182,Z1182⟩,⟨(R u111 Z2228 111),(R Z5819 u117 117),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3318,(R Z6794 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4848 u36 36) u76 76) u100 100),(R (R Z7848 u104 104) u116 116),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5366 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u111 Z2450 111),Z6098,(R u111 Z2450 111),(R u111 Z2450 111)⟩,⟨Z3547,Z6900,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z733 71),(R Z4976 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1756,Z1756⟩,⟨Z2671,Z6352,Z2671,Z2671⟩,⟨Z3805,Z7070,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4276 u90 90),Z7309,(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z5158 u84 84),Z977,Z977⟩,⟨(R Z2056 u36 36),(R (R (R Z5676 u36 36) u100 100) u117 117),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6715 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4720 u117 117),Z7617,(R u7 Z340 7)⟩,⟨(R Z1232 u87 87),Z5270,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2269,Z5868,Z2269,Z2269⟩,⟨Z3357,(R (R Z6816 u68 68) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4901 u76 76),Z599,Z599⟩,⟨Z1577,(R Z5407 u90 90),Z1577,Z1577⟩,⟨(R u57 Z2518 57),(R Z6150 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,Z6932,Z3620,Z3620⟩⟩,⟨⟨Z779,Z5010,Z779,Z779⟩,⟨Z1802,(R Z5544 u93 93),Z1802,Z1802⟩,⟨(R u126 Z2816 126),Z6420,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,Z7095,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4374 u36 36) u93 93) u100 100),(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5188 u84 84) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2128 121),(R (R Z5693 u36 36) u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3056 121),(R Z6736 u68 68),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4766 u76 76) u84 84),(R Z7678 u104 104),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R (R Z5327 u90 90) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2332 111),(R Z5996 u68 68),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3422,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),Z4931,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1637,Z5432,Z1637,Z1637⟩,⟨Z2593,(R Z6228 u116 116),Z2593,Z2593⟩,⟨Z3690,(R Z6990 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5073 u84 84) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1894,(R Z5576 u93 93),Z1894,Z1894⟩,⟨Z2849,Z6492,Z2849,Z2849⟩,⟨(R Z3976 u76 76),(R Z7150 u116 116),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3994 u76 76) u93 93),Z7169,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5081 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R (R Z5581 u93 93) u117 117),Z1908,Z1908⟩,⟨(R Z2872 u117 117),(R Z6516 u104 104),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z247,(R Z4400 u93 93),(R Z7484 u116 116),Z247⟩,⟨(R u30 Z1078 30),(R (R Z5194 u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5698 u36 36) u100 100) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3071,(R Z6742 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4778 u76 76),(R Z7703 u116 116),Z436⟩,⟨Z1373,(R (R Z5333 u90 90) u93 93),Z1373,Z1373⟩,⟨(R u126 Z2377 126),(R Z6016 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,(R (R Z6851 u68 68) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5444 u36 36) u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),Z6248,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3708,(R (R Z6999 u28 28) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4128 u84 84) u90 90),Z7223,(R u65 Z27 65)⟩,⟨Z897,(R (R Z5109 u84 84) u93 93),Z897,Z897⟩,⟨Z1957,Z5629,Z1957,Z1957⟩,⟨(R (R Z2926 u116 116) u128 128),Z6572,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R (R Z4475 u36 36) u100 100),Z7516,Z297⟩,⟨(R Z1128 u94 94),Z5212,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨(R u126 Z3207 126),(R Z6766 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z499,(R (R Z4825 u76 76) u93 93),(R Z7808 u104 104),Z499⟩,⟨Z1427,(R (R (R Z5354 u36 36) u90 90) u100 100),Z1427,Z1427⟩,⟨(R u111 Z2435 111),(R Z6062 u28 28),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨(R Z701 u94 94),(R Z4962 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,Z5502,Z1706,Z1706⟩,⟨Z2658,(R Z6310 u28 28),Z2658,Z2658⟩,⟨Z3763,Z7054,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4204,(R Z7288 u116 116),(R u1 Z43 1)⟩,⟨Z943,(R (R (R Z5133 u36 36) u84 84) u100 100),Z943,Z943⟩,⟨(R u71 Z2016 71),(R (R Z5663 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),(R Z6656 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4640,Z7581,(R u71 Z326 71)⟩,⟨Z1200,Z5237,Z1200,Z1200⟩,⟨Z2242,(R Z5832 u117 117),Z2242,Z2242⟩,⟨Z3326,(R Z6800 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z547,(R Z4865 u76 76),Z547,Z547⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5375 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2472,Z6116,Z2472,Z2472⟩,⟨Z3568,Z6909,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4992 u36 36) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2681,Z6368,Z2681,Z2681⟩,⟨Z3826,Z7075,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4296 u90 90),(R (R Z7360 u28 28) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,(R Z5171 u84 84),Z989,Z989⟩,⟨(R u57 Z2095 57),(R (R Z5681 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),(R Z6720 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4736 u76 76),Z7637,(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),Z5302,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5960 u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3376,(R Z6821 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z615,(R Z4908 u84 84),Z615,Z615⟩,⟨Z1589,(R Z5418 u93 93),Z1589,Z1589⟩,⟨(R u121 Z2548 121),Z6180,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z6940,Z3645,Z3645⟩⟩,⟨⟨Z788,(R Z5052 u117 117),Z788,Z788⟩,⟨(R Z1814 u100 100),(R Z5558 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2827,(R Z6444 u116 116),Z2827,Z2827⟩,⟨Z3863,Z7114,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4060 u90 90),(R Z7192 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5087 u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1921 u117 117),(R (R Z5588 u36 36) u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u87 87),(R Z6534 u28 28),(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z270,(R (R Z4405 u93 93) u117 117),Z7492,Z270⟩,⟨Z1103,(R Z5198 u90 90),Z1103,Z1103⟩,⟨Z2164,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2164,Z2164⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6749 u68 68),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4792 u76 76) u90 90),(R Z7737 u28 28),Z456⟩,⟨Z1378,(R (R Z5337 u90 90) u93 93),Z1378,Z1378⟩,⟨(R u126 Z2386 126),Z6032,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z6857 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u30 Z664 30),(R Z4944 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u1 Z1663 1),(R (R Z5448 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2618,Z6260,Z2618,Z2618⟩,⟨Z3716,Z7037,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4140 u84 84),Z7244,(R u65 Z31 65)⟩,⟨(R Z913 u84 84),(R (R Z5113 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1972 u104 104),(R Z5647 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2939 57),Z6588,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4488 u36 36) u100 100),(R (R Z7529 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2217,Z5772,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6779 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z515,(R (R (R Z4839 u36 36) u76 76) u100 100),Z7822,Z515⟩,⟨(R u30 Z1449 30),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u111 Z2440 111),Z6072,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3517,Z6892,Z3517,Z3517⟩⟩,⟨⟨Z705,(R Z4968 u93 93),Z705,Z705⟩,⟨Z1731,(R Z5511 u93 93),Z1731,Z1731⟩,⟨(R Z2662 u116 116),Z6324,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3780,Z7059,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,Z7295,(R u65 Z67 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5137 u36 36) u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5667 u36 36) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2959 121),(R Z6676 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4692,(R Z7593 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨Z1207,(R (R Z5252 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2248,Z5854,Z2248,Z2248⟩,⟨Z3335,(R Z6806 u68 68),Z3335,Z3335⟩⟩,⟨⟨Z553,(R Z4881 u76 76),Z553,Z553⟩,⟨Z1555,(R Z5380 u90 90),Z1555,Z1555⟩,⟨(R u111 Z2481 111),(R Z6130 u28 28),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3575,Z6919,Z3575,Z3575⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4997 u36 36) u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1765,(R (R (R Z5531 u36 36) u93 93) u100 100),Z1765,Z1765⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6384 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3830,Z7082,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4308 u90 90),(R Z7409 u116 116),(R Z163 u36 36)⟩,⟨Z1032,(R Z5181 u84 84),Z1032,Z1032⟩,⟨(R u121 Z2115 121),(R (R Z5685 u36 36) u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z6725 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R (R Z4751 u76 76) u84 84),(R Z7643 u28 28),Z387⟩,⟨(R u30 Z1305 30),(R Z5317 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5972 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3384,(R (R Z6829 u28 28) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z623,(R Z4914 u84 84),Z623,Z623⟩,⟨(R (R Z1603 u87 87) u93 93),(R Z5423 u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2570,(R Z6194 u28 28),Z2570,Z2570⟩,⟨Z3661,Z6955,Z3661,Z3661⟩⟩,⟨⟨Z800,(R Z5060 u84 84),Z800,Z800⟩,⟨Z1871,(R Z5565 u93 93),Z1871,Z1871⟩,⟨Z2833,(R Z6456 u28 28),Z2833,Z2833⟩,⟨Z3880,(R Z7128 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4084,Z7203,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5096 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R (R Z5592 u36 36) u100 100),Z1925,Z1925⟩,⟨Z2885,(R Z6544 u28 28),Z2885,Z2885⟩⟩,⟨⟨Z289,(R Z4414 u93 93),Z7500,Z289⟩,⟨Z1114,(R Z5202 u90 90),Z1114,Z1114⟩,⟨Z2175,(R (R Z5706 u36 36) u100 100),Z2175,Z2175⟩,⟨(R Z3120 u128 128),(R (R Z6754 u28 28) u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z484,(R (R Z4797 u76 76) u90 90),(R (R Z7743 u28 28) u104 104),Z484⟩,⟨Z1385,(R Z5341 u90 90),Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z6042,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3471,(R (R Z6869 u68 68) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z682,(R (R Z4948 u90 90) u117 117),Z682,Z682⟩,⟨(R u65 Z1692 65),(R (R Z5452 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,(R Z6276 u104 104),Z2632,Z2632⟩,⟨Z3735,Z7042,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4171 u84 84),(R Z7256 u28 28),Z35⟩,⟨Z917,(R (R Z5123 u84 84) u117 117),Z917,Z917⟩,⟨(R Z1976 u104 104),(R (R Z5654 u36 36) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2946 57),(R Z6610 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4510 u36 36) u100 100),(R (R Z7559 u104 104) u116 116),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5227 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2223,Z5799,Z2223,Z2223⟩,⟨(R u111 Z3257 111),(R Z6789 u68 68),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z531,(R (R (R Z4844 u36 36) u76 76) u100 100),(R (R Z7835 u104 104) u116 116),Z531⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5362 u36 36) u90 90) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u111 Z2446 111),(R Z6082 u104 104),(R u111 Z2446 111),(R u111 Z2446 111)⟩,⟨Z3524,(R Z6896 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),(R Z4972 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5518 u93 93),Z1744,Z1744⟩,⟨Z2667,Z6336,Z2667,Z2667⟩,⟨Z3789,Z7064,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4266 u36 36) u90 90) u100 100),Z7301,(R u65 Z71 65)⟩,⟨Z973,(R Z5148 u84 84),Z973,Z973⟩,⟨(R Z2053 u36 36),(R (R Z5671 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2963 121),Z6700,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4708,Z7606,(R u7 Z337 7)⟩,⟨Z1228,(R (R Z5256 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2255,(R Z5864 u117 117),Z2255,Z2255⟩,⟨Z3352,(R Z6811 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4892 u76 76),Z561,Z561⟩,⟨Z1566,(R Z5396 u90 90),Z1566,Z1566⟩,⟨Z2507,Z6140,Z2507,Z2507⟩,⟨Z3610,Z6925,Z3610,Z3610⟩⟩,⟨⟨Z771,Z5002,Z771,Z771⟩,⟨(R Z1789 u36 36),(R (R Z5538 u93 93) u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2812 126),Z6408,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3839,(R Z7090 u104 104),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4360,(R Z7442 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z5185 u84 84),Z1047,Z1047⟩,⟨(R u121 Z2123 121),(R (R (R Z5689 u36 36) u100 100) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3047 121),(R Z6733 u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z7663,(R u65 Z415 65)⟩,⟨Z1358,(R Z5322 u90 90),Z1358,Z1358⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5988 u68 68),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3390,(R (R Z6837 u68 68) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z4924,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1608 30),(R Z5428 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6212,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3672,Z6978,Z3672,Z3672⟩⟩,⟨⟨(R Z807 u76 76),(R Z5068 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1885,(R Z5571 u93 93),Z1885,Z1885⟩,⟨Z2839,(R Z6476 u104 104),Z2839,Z2839⟩,⟨Z3884,Z7141,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4123 u84 84),Z7216,(R u65 Z23 65)⟩,⟨Z877,(R (R Z5104 u84 84) u93 93),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5596 u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6554 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z293,Z4452,(R Z7510 u116 116),Z293⟩,⟨(R Z1123 u94 94),(R Z5206 u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z5727,Z2185,Z2185⟩,⟨(R u126 Z3197 126),(R Z6760 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4816 u76 76) u93 93),(R (R Z7764 u28 28) u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1390,(R Z5349 u90 90),Z1390,Z1390⟩,⟨(R u111 Z2430 111),Z6050,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3489,Z6884,Z3489,Z3489⟩⟩,⟨⟨Z691,Z4953,Z691,Z691⟩,⟨(R u65 Z1700 65),(R Z5484 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z6296,Z2652,Z2652⟩,⟨Z3756,Z7049,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4184 u84 84),Z7268,(R u1 Z39 1)⟩,⟨Z938,(R (R (R Z5128 u36 36) u84 84) u100 100),Z938,Z938⟩,⟨(R u7 Z1987 7),(R (R (R Z5659 u36 36) u100 100) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),Z6632,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4552,Z7571,(R u71 Z319 71)⟩,⟨Z1187,(R (R Z5231 u93 93) u117 117),Z1187,Z1187⟩,⟨Z2230,Z5820,Z2230,Z2230⟩,⟨Z3319,(R Z6795 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),(R Z4856 u76 76),(R Z7851 u116 116),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5368 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u111 Z2451 111),Z6100,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3548,Z6903,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z736 71),(R Z4978 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,(R (R (R Z5523 u36 36) u93 93) u100 100),Z1757,Z1757⟩,⟨Z2673,Z6356,Z2673,Z2673⟩,⟨Z3806,Z7071,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4284 u90 90),Z7316,(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z5167 u84 84),Z980,Z980⟩,⟨Z2083,(R (R Z5677 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6716 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4724,Z7622,(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5271,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2271,(R Z5869 u117 117),Z2271,Z2271⟩,⟨Z3359,(R Z6817 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z602,(R Z4903 u76 76),Z602,Z602⟩,⟨Z1578,(R Z5409 u90 90),Z1578,Z1578⟩,⟨(R u121 Z2535 121),(R Z6152 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z6934,Z3632,Z3632⟩⟩,⟨⟨Z780,Z5015,Z780,Z780⟩,⟨Z1803,(R Z5546 u93 93),Z1803,Z1803⟩,⟨(R u126 Z2818 126),Z6424,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,Z7096,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4376 u36 36) u93 93) u100 100),(R Z7452 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5189 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2131,(R (R (R Z5694 u36 36) u100 100) u117 117),Z2131,Z2131⟩,⟨(R u121 Z3057 121),(R Z6737 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4767 u76 76) u84 84),(R (R Z7680 u104 104) u116 116),(R u65 Z424 65)⟩,⟨Z1368,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1368,Z1368⟩,⟨(R u111 Z2334 111),(R Z6000 u68 68),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3424,(R (R Z6847 u28 28) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),Z4936,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1638,Z5435,Z1638,Z1638⟩,⟨Z2596,Z6232,Z2596,Z2596⟩,⟨Z3691,(R Z6993 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z811,(R (R (R Z5074 u84 84) u90 90) u93 93),Z811,Z811⟩,⟨Z1895,(R (R Z5577 u93 93) u117 117),Z1895,Z1895⟩,⟨Z2856,(R Z6496 u28 28),Z2856,Z2856⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7158 u104 104),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37660 ok37660)
