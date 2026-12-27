import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31964 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080992560946429963) (lf 90117) (lf 90117)) (node (lf 57727649128485) (lf 125359358771296) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912858317001) (lf 936849886958714892) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 12751536190) (lf 3178761) (lf 3178761))) (node (node (lf 1695889) (lf 15033663584) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 1053952272424058952) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 8191048005539336503318) (lf 1794139) (lf 1794139)) (lf 3162439)) (node (node (lf 118207768879251) (lf 1026932871938015272) (lf 118207768879251) (lf 118207768879251)) (node (lf 55531042086981) (lf 8486511200076538052698) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 747685506053357600) (lf 61029942616103) (lf 61029942616103)) (lf 3539313)) (node (node (lf 4228112407) (lf 1080983768879988826) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 7674638242969750470664) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080995317913796782) (lf 891806191687614506) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 16643981319))) (node (node (node (lf 872488965) (lf 1035911484024356888) (lf 872488965) (lf 872488965)) (node (lf 129204361715875) (lf 136355146301546) (lf 129204361715875) (lf 129204361715875)) (node (lf 8855378520966094717072) (lf 122055186694156) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326223) (lf 8781560015069509140550) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 112160656048204) (lf 3288604689) (lf 3288604689)) (node (lf 12819259543) (lf 8634085144969901506636) (lf 12819259543) (lf 12819259543)) (node (lf 999919527894007962) (lf 12349259798) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211601)) (node (node (lf 88520954929289) (lf 1035947767908483112) (lf 88520954929289) (lf 88520954929289)) (node (lf 1026937276964839618) (lf 1080989263351119972) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500755045) (lf 8191291205416773091360) (lf 66527500755045) (lf 66527500755045)) (lf 3383707)) (node (node (lf 6509830169) (lf 15704997994) (lf 6509830169) (lf 6509830169)) (node (lf 1679437) (lf 107761266884616) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 8781505959779352690736) (lf 132507191877809) (lf 132507191877809)) (lf 1008916274136809483))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 112162669314124) (lf 96768634421388) (lf 96768634421388)) (node (lf 14430134419) (lf 7305658332095684329492) (lf 14430134419) (lf 14430134419)) (node (lf 3244315) (lf 130855843250256) (lf 3244315) (lf 3244315))) (node (node (lf 1812127763) (lf 109962706092072) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 8265123246295321624660) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008928926708973726) (lf 936831192845123606) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490139)) (node (node (lf 87421711769747) (lf 136347898544168) (lf 87421711769747) (lf 87421711769747)) (node (lf 127008023044291) (lf 81372987424776) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642281) (lf 104464611000356) (lf 66528037642281) (lf 66528037642281)) (lf 83571944439832)) (node (node (lf 2885984291) (lf 117661435084876) (lf 2885984291) (lf 2885984291)) (node (lf 114362968211596) (lf 7453151215494289850380) (lf 114362968211596) (lf 114362968211596)) (node (lf 8523800663) (lf 909834889216999492) (lf 8523800663) (lf 8523800663)) (lf 1080980466318344203))) (node (node (node (lf 1155085) (lf 125354795368488) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 8043744296414825070664) (lf 12819226795) (lf 12819226795)) (node (lf 47834326425623) (lf 8191246162823429537812) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 117108257235091) (lf 1032232) (lf 117108257235091) (lf 117108257235091)) (node (lf 1597507) (lf 8412697199984778100822) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 936849887898239002) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 88521223397517) (lf 117660227829846) (lf 88521223397517) (lf 88521223397517)) (node (lf 57729796874249) (lf 720650714149552136) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 855775195645329446) (lf 1957999) (lf 1957999)) (lf 13690830859)) (node (node (lf 15302230181) (lf 14228111444) (lf 15302230181) (lf 15302230181)) (node (lf 13893198023) (lf 7453205258689818394636) (lf 13893198023) (lf 13893198023)) (node (lf 1720444884563640414) (lf 1071971072872398928) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026940568519524363)))) (node (node (node (node (lf 286731) (lf 136348502573176) (lf 286731) (lf 286731)) (node (lf 10920940892388331913224) (lf 136354475212896) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 132505178595529) (lf 7453340366678639755276) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293449) (lf 8781541999571487998020) (lf 3293449) (lf 3293449))) (node (node (lf 1433759) (lf 16107405424) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 8412670172889455689804) (lf 1466515) (lf 1466515)) (node (lf 1558297154224275482) (lf 7674566193072293806102) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3342663)) (node (node (lf 14429708439) (lf 1008922871206674472) (lf 14429708439) (lf 14429708439)) (node (lf 117111478853827) (lf 1035947769519194202) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 999900283084193824) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3252619)) (node (node (lf 10805829783) (lf 1080989266438127716) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 882806691161735176) (lf 120410282221763) (lf 120410282221763)) (node (lf 1076488969238724782) (lf 122057199960106) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1032203))) (node (node (node (lf 1409392645) (lf 1116987275789402136) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438178) (lf 16644030584) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1728595) (lf 1071933684510949388) (lf 1728595) (lf 1728595)) (node (lf 3277077) (lf 122059079008326) (lf 3277077) (lf 3277077))) (node (node (lf 10805715085) (lf 1008923974744932438) (lf 10805715085) (lf 10805715085)) (node (lf 16577454231) (lf 9150611993433217990732) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701911) (lf 7305793441184017317910) (lf 69825498701911) (lf 69825498701911)) (lf 3391829)) (node (node (lf 101715631349909) (lf 1035951066443415592) (lf 101715631349909) (lf 101715631349909)) (node (lf 56630151028807) (lf 1117021358905032810) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 130852622024736) (lf 62129454243913) (lf 62129454243913)) (lf 3506559)) (node (node (lf 123705863954585) (lf 112163608428616) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388872717) (lf 8191246156226359771144) (lf 44535388872717) (lf 44535388872717)) (node (lf 974931) (lf 8191246178216592326704) (lf 974931) (lf 974931)) (lf 109960223506504))) (node (node (node (lf 79791760605864921497911300) (lf 8265105198911463276568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228259887) (lf 1080981570796257366) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 792714905257377812) (lf 1744981) (lf 1744981)) (node (lf 3244321) (lf 130856782774366) (lf 3244321) (lf 3244321))) (node (node (lf 12013707411) (lf 136350985551912) (lf 12013707411) (lf 12013707411)) (node (lf 104466155389082) (lf 9150611997831264501844) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843297) (lf 999881587628425238) (lf 1843297) (lf 1843297)) (lf 3408225)) (node (node (lf 120407060603027) (lf 14228488276) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466154191170060422) (lf 82472499068936) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 999889284209819684) (lf 1925227) (lf 1925227)) (lf 117658214260822)) (node (node (lf 11208532131) (lf 128656551526476) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 6272568601973985820684) (lf 6376005711) (lf 6376005711)) (node (lf 2040055) (lf 107764488405060) (lf 2040055) (lf 2040055)) (lf 116556688949259))) (node (node (node (lf 1207006482449645572) (lf 136349911810088) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040583343) (lf 981894678385999944) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419007622332438) (lf 909808495569223700) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3326251)) (node (node (lf 954848893111279762) (lf 126456320278568) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 13356277955) (lf 8486511197877514797142) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 8191210137324945391642) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 87971467575444) (lf 136351925502072) (lf 87971467575444) (lf 87971467575444)) (node (lf 114912455614601) (lf 7674584199774221926408) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574799) (lf 936839988938145830) (lf 69826572574799) (lf 69826572574799)) (lf 14362001419)) (node (node (lf 10847144907794593103878) (lf 126458199326806) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 747674510937079820) (lf 16040714439) (lf 16040714439)) (node (lf 2040049) (lf 122058139566174) (lf 2040049) (lf 2040049)) (lf 119855828156506)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080949682677350424) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1342130965958639626) (lf 131956697071716) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132506252353741) (lf 891789699013197836) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260685) (lf 8191291225207982391364) (lf 3260685) (lf 3260685))) (node (node (lf 1187857) (lf 116560716070996) (lf 1187857) (lf 1187857)) (node (lf 12416606359) (lf 954875279644983372) (lf 12416606359) (lf 12416606359)) (node (lf 122610245066955) (lf 7305658333195195957270) (lf 122610245066955) (lf 122610245066955)) (lf 3244363)) (node (node (lf 13745439023113) (lf 116556688949288) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182403) (lf 8855464099248444571744) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 882793494874718240) (lf 131407143297191) (lf 131407143297191)) (lf 3449251)) (node (node (lf 12819095707) (lf 13423296584) (lf 12819095707) (lf 12819095707)) (node (lf 129206509461699) (lf 999900281473581064) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856716849) (lf 909828291610361904) (lf 62129856716849) (lf 62129856716849)) (lf 125356808634379))) (node (node (node (lf 73735) (lf 116558433779736) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1026930678686318664) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151123) (lf 675621314945531924) (lf 5839151123) (lf 5839151123)) (node (lf 3277079) (lf 1071965570348154950) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 1117015863360159840) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287270038) (lf 1080976069211586636) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 123710025195727) (lf 108861718052886) (lf 123710025195727) (lf 123710025195727)) (lf 3359063)) (node (node (lf 720660063086346376) (lf 1080989262411497512) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 98531217821735768226848774) (lf 7231754255613330292744) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273269289) (lf 7674593222366639472676) (lf 57731273269289) (lf 57731273269289)) (lf 85772108619800)) (node (node (lf 123705863905425) (lf 123158724870216) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912724082885) (lf 114358336749576) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023603) (lf 114361021104176) (lf 2023603) (lf 2023603)) (lf 1053954470104891403))) (node (node (node (lf 900803498022609030) (lf 981868290106933272) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4228243495) (lf 1035953271103864932) (lf 4228243495) (lf 4228243495)) (node (lf 186922681532436) (lf 101165002719252) (lf 186922681532436) (lf 186922681532436)) (lf 3227943)) (node (node (lf 14161207443) (lf 14362001448) (lf 14161207443) (lf 14161207443)) (node (lf 12819325103) (lf 9150621005030519259220) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457250336) (lf 87971265249306) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3514795)) (node (node (lf 120409073901723) (lf 15302230116) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259987013) (lf 693629116385280008) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 96768163708966) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 126452897726504)) (node (node (lf 12013854883) (lf 117661971955796) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 7453160222693544607756) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 1071965575314260038) (lf 2039929) (lf 2039929)) (lf 1026938369496236043))) (node (node (node (lf 112711552966797) (lf 109962706780232) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795094032) (lf 8855464086054305038408) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609976533143) (lf 122055723565076) (lf 122609976533143) (lf 122609976533143)) (lf 3309875)) (node (node (lf 1237015) (lf 954873077803057192) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 8634103164865969160278) (lf 14161600707) (lf 14161600707)) (node (lf 1603338648727093284) (lf 114359544709146) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3309935)) (node (node (lf 1302559) (lf 1035937877001551944) (lf 1302559) (lf 1302559)) (node (lf 936859236700815496) (lf 828753600028393480) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192090855) (lf 999890383721447462) (lf 132507192090855) (lf 132507192090855)) (lf 15301927012)) (node (node (lf 1035923583015338118) (lf 14362329174) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62127843434573) (lf 93467883945996) (lf 62127843434573) (lf 62127843434573)) (node (lf 3187075) (lf 882809987549134910) (lf 3187075) (lf 3187075)) (lf 1080987063388209163)))) (node (node (node (node (lf 1335443) (lf 954846689523728408) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 131956831289446) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085524113) (lf 909804097522712588) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 130855037943876) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 126456320720998) (lf 5435957261) (lf 5435957261)) (node (lf 12416508055) (lf 8855401037858544992332) (lf 12416508055) (lf 12416508055)) (node (lf 122060489244874) (lf 96767089967126) (lf 122060489244874) (lf 122060489244874)) (lf 3391821)) (node (node (lf 1261025489527668744) (lf 1035945568885194792) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 125908377247941) (lf 8855473108646722584676) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857387475110) (lf 7674755349754201849888) (lf 130857387475110) (lf 130857387475110)) (lf 3187075)) (node (node (lf 14966841503) (lf 14631256154) (lf 14966841503) (lf 14966841503)) (node (lf 1053955576194228418) (lf 104462731952136) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1657386792661942320) (lf 101166881767472) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 954873081225707592))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 1117002671233892424) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916739) (lf 7674566191972782178324) (lf 14295916739) (lf 14295916739)) (node (lf 3490073) (lf 13556842570) (lf 3490073) (lf 3490073))) (node (node (lf 14027202705) (lf 1117019161895043174) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 8412679184486756958292) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099727) (lf 111060741341206) (lf 122610245099727) (lf 122610245099727)) (lf 3359067)) (node (node (lf 828750302635262088) (lf 1117019159478976552) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 127007083520195) (lf 630578721601978376) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 7674638258362913259556) (lf 66527500738633) (lf 66527500738633)) (lf 954846692946640920)) (node (node (lf 1008894837821472912) (lf 131954818023496) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 9127657480) (lf 114362968260804) (lf 114362968260804)) (node (lf 8523817079) (lf 11812012080) (lf 8523817079) (lf 8523817079)) (lf 981901273039798283))) (node (node (node (lf 106507) (lf 8855473066865280729112) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 136351925125240) (lf 11879702695) (lf 11879702695)) (node (lf 117112082825364) (lf 7674728321559367811092) (lf 117112082825364) (lf 117112082825364)) (lf 3375401)) (node (node (lf 1220629) (lf 15435874344) (lf 1220629) (lf 1220629)) (node (lf 516129) (lf 1053958869493825620) (lf 516129) (lf 516129)) (node (lf 123710025113761) (lf 765696606027989018) (lf 123710025113761) (lf 123710025113761)) (lf 3424613)) (node (node (lf 981886983952629915) (lf 16644407416) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 57729259986953) (lf 6493974564656153624584) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973834954) (lf 999900283486847014) (lf 15973834954) (lf 15973834954)) (lf 116559775957003)) (node (node (lf 125905692565667) (lf 126458065109076) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (node (lf 25233924200) (lf 111063023288394) (lf 25233924200) (lf 25233924200)) (lf 1117010364392734806))) (node (node (node (lf 81605370723245044590002182) (lf 13691486284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 131953275027628) (lf 9150620998433449492552) (lf 131953275027628) (lf 131953275027628)) (node (lf 1108007568553951382) (lf 5903651740395191353366) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506497)) (node (node (lf 10256777027746147745798) (lf 1117002666804314152) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 55530505150531) (lf 1035945570495938646) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369535652) (lf 6125057710773940551712) (lf 15369535652) (lf 15369535652)) (lf 3441009)) (node (node (lf 6375612447) (lf 116559776301140) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 8191102041038283653128) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 999900283755282474) (lf 132507192058031) (lf 132507192058031)) (lf 15704342535)) (node (node (lf 26940786663433) (lf 128657491050586) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418129) (lf 792710507210866700) (lf 62127843418129) (lf 62127843418129)) (node (lf 3318163) (lf 111063425695806) (lf 3318163) (lf 3318163)) (lf 1035953267681312868))))) (node (node (node (node (node (lf 155653) (lf 128651317035019) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 126458870415456) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573325) (lf 12349177868) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 130854635290686) (lf 3211529) (lf 3211529))) (node (node (lf 1302663) (lf 15302099044) (lf 1302663) (lf 1302663)) (node (lf 168228701880338) (lf 9150666034429723279432) (lf 168228701880338) (lf 168228701880338)) (node (lf 52232909905995) (lf 693636812966674454) (lf 52232909905995) (lf 52232909905995)) (lf 3211591)) (node (node (lf 10671562903) (lf 1117004865827602472) (lf 10671562903) (lf 10671562903)) (node (lf 55530505150469) (lf 9150593986731289870426) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731273252903) (lf 96767761055776) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 6375596055) (lf 1117012565899018330) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 96766150443016) (lf 113813212455107) (lf 113813212455107)) (node (lf 8855513644349823500462) (lf 111062083518506) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 16644104312))) (node (node (node (lf 1409359877) (lf 83571339755544) (lf 1409359877) (lf 1409359877)) (node (lf 129205167055019) (lf 15704506474) (lf 129205167055019) (lf 129205167055019)) (node (lf 8855446076609906966672) (lf 9396092940) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178773) (lf 114362497499206) (lf 3178773) (lf 3178773))) (node (node (lf 5436088337) (lf 963886878959517780) (lf 5436088337) (lf 5436088337)) (node (lf 12013854871) (lf 8855446073854818779212) (lf 12013854871) (lf 12013854871)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 101715631349911) (lf 1117012562409111592) (lf 101715631349911) (lf 101715631349911)) (node (lf 1026937276964864197) (lf 1053968765098475622) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 57731273498697) (lf 936836690403262496) (lf 57731273498697) (lf 57731273498697)) (lf 3408255)) (node (node (lf 10625756950164884619280) (lf 16107651184) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 44535388921925) (lf 8191237149027105013768) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 107763951239216) (lf 16174948529) (lf 16174948529)) (lf 1053952271081603083))) (node (node (node (lf 40134926082057) (lf 10201579544) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 116560715825236) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 91269397528596) (lf 14698569923) (lf 14698569923)) (node (lf 3277083) (lf 999913473465630800) (lf 3277083) (lf 3277083))) (node (node (lf 3422773267) (lf 119858310889512) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 8634058127770183745620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008928926708908190) (lf 122055857782806) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277151)) (node (node (lf 102815008792731) (lf 1523884) (lf 102815008792731) (lf 102815008792731)) (node (lf 127008023109831) (lf 666607518621007880) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129453998121) (lf 936838889426518052) (lf 62129453998121) (lf 62129453998121)) (lf 1278087)) (node (node (lf 2886000675) (lf 119860458373196) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 936856486981271620) (lf 7986798679) (lf 7986798679)) (lf 1117009264881107028))) (node (node (node (lf 1206973497100812292) (lf 126454307012648) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452267) (lf 8265105225299742343240) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 891794097059708948) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 117108525670547) (lf 116560715481128) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 12349292570) (lf 7181475939) (lf 7181475939)) (lf 3211625)) (node (node (lf 86322065875085) (lf 119859251085402) (lf 86322065875085) (lf 86322065875085)) (node (lf 12101532530700077023300) (lf 6125057697579801018376) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129856929895) (lf 108862791794726) (lf 62129856929895) (lf 62129856929895)) (lf 14228185172)) (node (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 87970325725196) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563640382) (lf 14899675230) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1053962166686400523)))) (node (node (node (node (lf 286739) (lf 85772107841560) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 15033417824) (lf 1400875) (lf 1400875)) (node (lf 123709085556937) (lf 7305793435686459179020) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 7674755369545411149892) (lf 3178765) (lf 3178765))) (node (node (lf 1695903) (lf 16644276344) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 8634031101774372962380) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224209946) (lf 87970996813846) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3457353)) (node (node (lf 7895918115861830975622) (lf 1026937269984591912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125907571876035) (lf 9150666044325327929434) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798886) (lf 101165808025632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375481)) (node (node (lf 12819112095) (lf 125355869323364) (lf 12819112095) (lf 12819112095)) (node (lf 129206375243971) (lf 891813890416492552) (lf 129206375243971) (lf 129206375243971)) (node (lf 1974385) (lf 11409358890) (lf 1974385) (lf 1974385)) (lf 112162668904459))) (node (node (node (lf 4630683653) (lf 12483493912) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064430763) (lf 918844287629230152) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5839167571) (lf 828744804740546580) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 13288407110) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 1080981568782991446) (lf 11879456909) (lf 11879456909)) (node (lf 16577257623) (lf 1026932873683042380) (lf 16577257623) (lf 16577257623)) (node (lf 69825364451415) (lf 7453367393773962166294) (lf 69825364451415) (lf 69825364451415)) (lf 3424597)) (node (node (lf 101715094446217) (lf 123153758814248) (lf 101715094446217) (lf 101715094446217)) (node (lf 56630687899719) (lf 6124949611188743929864) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243881) (lf 1071944679627227168) (lf 62129454243881) (lf 62129454243881)) (lf 83571943604235)) (node (node (lf 88521223381137) (lf 116561655005256) (lf 88521223381137) (lf 88521223381137)) (node (lf 1495239061920104516) (lf 7674755336560062316552) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 891809490222497840) (lf 811091) (lf 811091)) (lf 109959619084299))) (node (node (node (lf 79791760605869319544422404) (lf 8855401009271242670104) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3154468903) (lf 1035947773545726042) (lf 3154468903) (lf 3154468903)) (node (lf 186922681647172) (lf 936849887495585812) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277089) (lf 15972810856) (lf 3277089) (lf 3277089))) (node (node (lf 14161191059) (lf 1523752) (lf 14161191059) (lf 14161191059)) (node (lf 102816283967642) (lf 1026937271729553492) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 6272613645666841002010) (lf 53332689952801) (lf 53332689952801)) (lf 3440993)) (node (node (lf 120409073885339) (lf 14362706006) (lf 120409073885339) (lf 120409073885339)) (node (lf 8486466157489704943750) (lf 675614717875765256) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61030076801099) (lf 828759099599880230) (lf 61030076801099) (lf 61030076801099)) (lf 131951865233419)) (node (node (lf 11476967587) (lf 131955086458956) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 828744804203675660) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 936857586492899398) (lf 16577781975) (lf 16577781975)) (lf 981902375571374166))) (node (node (node (lf 95118293082253) (lf 10470015016) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 8412724213885960978504) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 114359142055956) (lf 122609976631495) (lf 122609976631495)) (lf 3178801)) (node (node (lf 116558434312338) (lf 128655343566888) (lf 116558434312338) (lf 116558434312338)) (node (lf 13624713411) (lf 8634085150467459645526) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339076) (lf 7674728324857902694426) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457387)) (node (node (lf 87971467575436) (lf 12483657854) (lf 87971467575436) (lf 87971467575436)) (node (lf 114912455598217) (lf 8191093033839028895752) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826572574767) (lf 122056931524646) (lf 69826572574767) (lf 69826572574767)) (lf 14630838362)) (node (node (lf 11745419427) (lf 128657222615126) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 7305676342096147333132) (lf 16040845519) (lf 16040845519)) (node (lf 2040033) (lf 1071978769453793374) (lf 2040033) (lf 2040033)) (lf 119855223881739)))) (node (node (node (node (lf 1204359) (lf 85772108546072) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 136354743648356) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085556881) (lf 8781541968785162420236) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 936856481612562500) (lf 3293453) (lf 3293453))) (node (node (lf 1140957193) (lf 117660227698774) (lf 1140957193) (lf 1140957193)) (node (lf 12819308711) (lf 8265105227498765598796) (lf 12819308711) (lf 12819308711)) (node (lf 122610245066907) (lf 91269531746326) (lf 122610245066907) (lf 122610245066907)) (lf 3293515)) (node (node (lf 18143619768329) (lf 981902372551442472) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111747322053) (lf 1026943868799320160) (lf 117111747322053) (lf 117111747322053)) (node (lf 135805189808295) (lf 7674737335355692335136) (lf 135805189808295) (lf 135805189808295)) (lf 3473785)) (node (node (lf 14966579355) (lf 13691732044) (lf 14966579355) (lf 14966579355)) (node (lf 129207314800843) (lf 101164197412872) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 936849889374634032) (lf 62129454063665) (lf 62129454063665)) (lf 128655343566859))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1035937877941076040) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 7305604288900155785236) (lf 6107586579) (lf 6107586579)) (node (lf 3293463) (lf 114362765934666) (lf 3293463) (lf 3293463))) (node (node (lf 14026940553) (lf 123155772325984) (lf 14026940553) (lf 14026940553)) (node (lf 1107986675349635222) (lf 1117004866230616140) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025195679) (lf 8191246163922941165590) (lf 123710025195679) (lf 123710025195679)) (lf 3408215)) (node (node (lf 828750302635278484) (lf 1117018059967332392) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 98531217821735768159698950) (lf 7453115184498247565320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642341) (lf 8191102056431446442020) (lf 66528037642341) (lf 66528037642341)) (lf 83571943735320)) (node (node (lf 725166411895472272) (lf 125357748158536) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 114912724082829) (lf 8191291192222633558024) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 8191291214212866113584) (lf 1728691) (lf 1728691)) (lf 1080976068271767563))) (node (node (node (lf 109960827576454) (lf 1008889887871205400) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 1080990366889279590) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 104463537258516) (lf 117112149942421) (lf 117112149942421)) (lf 3260711)) (node (node (lf 12013756563) (lf 14630469672) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 1035944470984310868) (lf 12819325087) (lf 12819325087)) (node (lf 1585320401457250336) (lf 8191075029336124031002) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3539297)) (node (node (lf 120409073868947) (lf 15436447846) (lf 120409073868947) (lf 120409073868947)) (node (lf 40136939708425) (lf 6051252706886319079432) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 8191147093527231856678) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9060728872)) (node (node (lf 12013887651) (lf 119860995244116) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 7674521151578461880332) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161192) (lf 936859785516154954) (lf 206716307161192) (lf 206716307161192)) (lf 1035945571099918422))) (node (node (node (lf 94568470151309) (lf 136350985846904) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849709) (lf 9150611991234194735176) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068439) (lf 9932963860) (lf 135804653068439) (lf 135804653068439)) (lf 3350935)) (node (node (lf 47830433718291) (lf 1026930672914726952) (lf 47830433718291) (lf 47830433718291)) (node (lf 14161633475) (lf 8855464093750886432854) (lf 14161633475) (lf 14161633475)) (node (lf 1876164) (lf 936833391868379162) (lf 1876164) (lf 1876164)) (lf 3342703)) (node (node (lf 2214846491) (lf 1117002670294368328) (lf 2214846491) (lf 2214846491)) (node (lf 110514207752328) (lf 7010510420318724866056) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507192090831) (lf 8781650069469870669862) (lf 132507192090831) (lf 132507192090831)) (lf 15301640203)) (node (node (lf 26940786663461) (lf 123159932829786) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 828759097855049740) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 7674737351848366751806) (lf 3227907) (lf 3227907)) (lf 1117015861950873696)))) (node (node (node (node (lf 1597587) (lf 963853888912687128) (lf 1597587) (lf 1597587)) (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178546321) (lf 8781559983183671934988) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244303) (lf 999906876395864132) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 136351925371000) (lf 2214731785) (lf 2214731785)) (node (lf 16577405095) (lf 9150548943038434689100) (lf 16577405095) (lf 16577405095)) (node (lf 122060489244826) (lf 792716004769005590) (lf 122060489244826) (lf 122060489244826)) (lf 3457357)) (node (node (lf 88520954929301) (lf 1117010363385823272) (lf 88520954929301) (lf 88520954929301)) (node (lf 954875284611965122) (lf 9150621013826612281444) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 135255433986214) (lf 111061412429856) (lf 135255433986214) (lf 135255433986214)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 15033909344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1053962173398221003) (lf 855758702970912776) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1657386792259289136) (lf 1071957878195994672) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 963880280480464968))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (node (lf 96768634470564) (lf 954875283671515212) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916691) (lf 87970862596116) (lf 14295916691) (lf 14295916691)) (node (lf 3522841) (lf 999910174930747466) (lf 3522841) (lf 3522841))) (node (node (lf 7674638256168252833928) (lf 1117024659453182064) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16644513944) (lf 8486466160781729382484) (lf 16644513944) (lf 16644513944)) (node (lf 122610245099679) (lf 909809595080851478) (lf 122610245099679) (lf 122610245099679)) (lf 3391835)) (node (node (lf 1269787) (lf 126452293746728) (lf 1269787) (lf 1269787)) (node (lf 118211393167559) (lf 6124985639985762959368) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500738601) (lf 792723701350400036) (lf 66527500738601) (lf 66527500738601)) (lf 963853892201398296)) (node (node (lf 1008894837687255184) (lf 136352864600136) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 936861435992506508) (lf 130851011411976) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147495) (lf 130853695766576) (lf 8121147495) (lf 8121147495)) (lf 1008922873824018516))) (node (node (node (lf 221195) (lf 1277992) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 9150503904843137646664) (lf 12819243183) (lf 12819243183)) (node (lf 117112082825364) (lf 882786897804951572) (lf 117112082825364) (lf 117112082825364)) (lf 3457321)) (node (node (lf 1243006692703223812) (lf 15704342568) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228259873) (lf 1080980467258097748) (lf 4228259873) (lf 4228259873)) (node (lf 15101321377) (lf 828759098794573850) (lf 15101321377) (lf 15101321377)) (lf 3457381)) (node (node (lf 981886983818403986) (lf 1409150) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729796874309) (lf 7305631303900850290696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15973834922) (lf 101166210678822) (lf 15973834922) (lf 15973834922)) (lf 1523847)) (node (node (lf 11544076450) (lf 128657088397396) (lf 11544076450) (lf 11544076450)) (node (lf 14027448519) (lf 7453178237092054122508) (lf 14027448519) (lf 14027448519)) (node (lf 16712130745) (lf 13960151120) (lf 16712130745) (lf 16712130745)) (lf 117656804900950))) (node (node (node (lf 1187975) (lf 14228357204) (lf 1187975) (lf 1187975)) (node (lf 1080961229026328720) (lf 1035937873914544200) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108003719927611542) (lf 828747003898052630) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522881)) (node (node (lf 10256777031044749778950) (lf 954875276826345512) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 46734412161093) (lf 9150639020528540401750) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369535652) (lf 6493992592248802672672) (lf 15369535652) (lf 15369535652)) (lf 3457393)) (node (node (lf 2080595991) (lf 981902378054402134) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 747672311913824264) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994831) (lf 101166479114282) (lf 131407411994831) (lf 131407411994831)) (lf 15704580202)) (node (node (lf 57727649128487) (lf 131956025983066) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192777) (lf 8781442889593360089100) (lf 62128917192777) (lf 62128917192777)) (node (lf 3482023) (lf 114361960628286) (lf 3482023) (lf 3482023)) (lf 1080989262411497483))))) (node (node (node (node (node (lf 286725) (lf 131950456062064) (lf 286725) (lf 286725)) (node (lf 57727649128457) (lf 128657893703776) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178595533) (lf 999900281742016524) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227913) (lf 7453376426261984362564) (lf 3227913) (lf 3227913))) (node (node (lf 1433735) (lf 15436316774) (lf 1433735) (lf 1433735)) (node (lf 1532083) (lf 1080973870188331080) (lf 1532083) (lf 1532083)) (node (lf 52232909840411) (lf 828750302432985110) (lf 52232909840411) (lf 52232909840411)) (lf 3227975)) (node (node (lf 14429659287) (lf 112158642372648) (lf 14429659287) (lf 14429659287)) (node (lf 97926090784102505085681668) (lf 8486529214475047567450) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 792721502327144480) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 6375858207) (lf 1026943871886327904) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 8191147077034557440008) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317913600174) (lf 8191264189316566958122) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 16643981323))) (node (node (node (lf 2483101701) (lf 11543969816) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (node (lf 8855446076609906933904) (lf 130851279847436) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3195157) (lf 8191291226307494019142) (lf 3195157) (lf 3195157))) (node (node (lf 5436219409) (lf 981901277469032532) (lf 5436219409) (lf 5436219409)) (node (lf 12819161239) (lf 9150593979034708475980) (lf 12819161239) (lf 12819161239)) (node (lf 53332690034775) (lf 104463671476246) (lf 53332690034775) (lf 53332690034775)) (lf 3342673)) (node (node (lf 101715094462601) (lf 119855223881768) (lf 101715094462601) (lf 101715094462601)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 57731273498665) (lf 122056528871456) (lf 57731273498665) (lf 57731273498665)) (lf 3441023)) (node (node (lf 88521357631641) (lf 16644522104) (lf 88521357631641) (lf 88521357631641)) (node (lf 44535388921869) (lf 882780300735184904) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507124760752) (lf 7674737344151785357360) (lf 132507124760752) (lf 132507124760752)) (lf 1080973870792310856))) (node (node (node (lf 79790579942186610048679940) (lf 8412616101106624823320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719403) (lf 1008923976758198358) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 747678908983590932) (lf 14698569875) (lf 14698569875)) (node (lf 3293467) (lf 1071971067906293840) (lf 3293467) (lf 3293467))) (node (node (lf 10134659219) (lf 125355869110312) (lf 10134659219) (lf 10134659219)) (node (lf 104466155454634) (lf 8486511196778003169364) (lf 104466155454634) (lf 104466155454634)) (node (lf 1008928926440472734) (lf 10067181590) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163)) (node (node (lf 120407194837147) (lf 13423181896) (lf 120407194837147) (lf 120407194837147)) (node (lf 7896134315035445444742) (lf 6272568599774962565128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 122056797306916) (lf 66527500509225) (lf 66527500509225)) (lf 1277963)) (node (node (lf 3422871587) (lf 123158993305676) (lf 3422871587) (lf 3422871587)) (node (lf 5436465227) (lf 81373255860236) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 13154844740) (lf 16712130791) (lf 16712130791)) (lf 116556688949255))) (node (node (node (lf 9887797105876965343236) (lf 128653330300968) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819226791) (lf 8265123239698251857992) (lf 12819226791) (lf 12819226791)) (node (lf 12618104422856248672326) (lf 8781541973183208931348) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260715)) (node (node (lf 117108525703317) (lf 117660227125288) (lf 117108525703317) (lf 117108525703317)) (node (lf 5033730115) (lf 9150566962934502342742) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 7674701303260138422298) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 88521223348365) (lf 123157785968736) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574827) (lf 8191246172719034187814) (lf 69826572574827) (lf 69826572574827)) (lf 14227767307)) (node (node (lf 10846892702916925472774) (lf 123159664394326) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040714443) (lf 720652913172807692) (lf 16040714443) (lf 16040714443)) (node (lf 1720444884563509310) (lf 1507432) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 1080983764853276683)))) (node (node (node (node (lf 548883) (lf 10470227992) (lf 548883) (lf 548883)) (node (lf 1342097980609806346) (lf 126459138850916) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 132505178579145) (lf 7453376395475658784780) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195149) (lf 909834883848290372) (lf 3195149) (lf 3195149))) (node (node (lf 1695919) (lf 1278078) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 8855392030659290234956) (lf 12550824083) (lf 12550824083)) (node (lf 1558295504352788506) (lf 8191075027137100775446) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162443)) (node (node (lf 1253401) (lf 1035944469373550632) (lf 1253401) (lf 1253401)) (node (lf 117111747289283) (lf 1117012562812010586) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 104464342564896) (lf 135805726941383) (lf 135805726941383)) (lf 3408249)) (node (node (lf 14966595743) (lf 1117019162968784998) (lf 14966595743) (lf 14966595743)) (node (lf 129207314784459) (lf 936849886690279432) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913489) (lf 999892582744703018) (lf 62129856913489) (lf 62129856913489)) (lf 116560715481099))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578930204834) (lf 963880283903017032) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 6107603027) (lf 7674521155976508391444) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 999907975907491910) (lf 3211543) (lf 3211543))) (node (node (lf 14026940557) (lf 119857237442650) (lf 14026940557) (lf 14026940557)) (node (lf 855785096216887446) (lf 1035940072937799756) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 105784551419033653416149022) (lf 7674728322658879438870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473749)) (node (node (lf 101715631349897) (lf 1035953265466703912) (lf 101715631349897) (lf 101715631349897)) (node (lf 98530627489893313900199942) (lf 6272523563778688778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 6494001601647080685604) (lf 66527500755017) (lf 66527500755017)) (lf 117656804573195)) (node (node (lf 123705863938201) (lf 117661166649416) (lf 123705863938201) (lf 123705863938201)) (node (lf 1495239061920104460) (lf 111059801817096) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1666396739890462770) (lf 7674755358550294872112) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981896874993221643))) (node (node (node (lf 110511187435657) (lf 963853891597418520) (lf 110511187435657) (lf 110511187435657)) (node (lf 4228243499) (lf 1117012566838542426) (lf 4228243499) (lf 4228243499)) (node (lf 186922681647124) (lf 12349243412) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162407) (lf 1071978764487688286) (lf 3162407) (lf 3162407))) (node (node (lf 10403111059) (lf 13422362664) (lf 10403111059) (lf 10403111059)) (node (lf 855786745484361882) (lf 8634112170965712289876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818512) (lf 7010483408616565243930) (lf 193520556818512) (lf 193520556818512)) (lf 3473761)) (node (node (lf 102815008776339) (lf 14631141466) (lf 102815008776339) (lf 102815008776339)) (node (lf 1646665) (lf 7231817306008113594376) (lf 1646665) (lf 1646665)) (node (lf 61030076604459) (lf 7010555472807673069606) (lf 61030076604459) (lf 61030076604459)) (lf 1105960)) (node (node (lf 12013838499) (lf 136353133035596) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 7231799293808627335180) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 13289062470) (lf 2023655) (lf 2023655)) (lf 1008923973335646294))) (node (node (node (lf 112710479126669) (lf 1409180) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703081) (lf 9150593976835685220424) (lf 7583703081) (lf 7583703081)) (node (lf 122609976631447) (lf 8191291198819703324692) (lf 122609976631447) (lf 122609976631447)) (lf 3211569)) (node (node (lf 116558702747794) (lf 12483280936) (lf 116558702747794) (lf 116558702747794)) (node (lf 14161584323) (lf 9150593984532266614870) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727339044) (lf 882790196339834906) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3506539)) (node (node (lf 86321998758028) (lf 963880282963492936) (lf 86321998758028) (lf 86321998758028)) (node (lf 114362699792580) (lf 738665112659066888) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438324327) (lf 11140923430) (lf 69826438324327) (lf 69826438324327)) (lf 14630469643)) (node (node (lf 15503515811) (lf 131955757547606) (lf 15503515811) (lf 15503515811)) (node (lf 8781650092566125297862) (lf 7453250294686092181516) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974497) (lf 130854232637544) (lf 1974497) (lf 1974497)) (lf 1035951068658057312)))) (node (node (node (node (lf 1335431) (lf 94568200863768) (lf 1335431) (lf 1335431)) (node (lf 96218878664867) (lf 15301853284) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178579089) (lf 111060070252556) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326221) (lf 122058944790596) (lf 3326221) (lf 3326221))) (node (node (lf 2214731789) (lf 119859250954330) (lf 2214731789) (lf 2214731789)) (node (lf 12819308695) (lf 8412679180088710447180) (lf 12819308695) (lf 12819308695)) (node (lf 122610245001371) (lf 765694407004733462) (lf 122610245001371) (lf 122610245001371)) (lf 3342667)) (node (node (lf 18143619751945) (lf 1008923970718318632) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907840344261) (lf 1035951068054077536) (lf 125907840344261) (lf 125907840344261)) (node (lf 135255904018630) (lf 108862389141536) (lf 135255904018630) (lf 135255904018630)) (lf 3506553)) (node (node (lf 12819095703) (lf 14228602964) (lf 12819095703) (lf 12819095703)) (node (lf 129207314768067) (lf 7305766411889671651336) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792662138960) (lf 12349472816) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 131953878499339))) (node (node (node (lf 319495) (lf 119856968712216) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 1053952276450590792) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 6493974571253223391252) (lf 14430150867) (lf 14430150867)) (node (lf 3326231) (lf 936859780147445834) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 1035953269090599012) (lf 11879587985) (lf 11879587985)) (node (lf 1107989974287171734) (lf 8043744303011894837332) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025162959) (lf 891795196571336726) (lf 123710025162959) (lf 123710025162959)) (lf 3424599)) (node (node (lf 828746454143238280) (lf 125352782102568) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 113812943986883) (lf 7674476113383164837896) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129454227529) (lf 747687705076613156) (lf 62129454227529) (lf 62129454227529)) (lf 10201653272)) (node (node (lf 1008894837821505688) (lf 126457259802696) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 112713566560397) (lf 936823496263729160) (lf 112713566560397) (lf 112713566560397)) (node (lf 16510501042) (lf 936845486496284720) (lf 16510501042) (lf 16510501042)) (lf 112158642372619))) (node (node (node (lf 109961364447366) (lf 8486529178191163850776) (lf 109961364447366) (lf 109961364447366)) (node (lf 7449600047) (lf 1117019163908309094) (lf 7449600047) (lf 7449600047)) (node (lf 14295908548) (lf 855765300040679444) (lf 14295908548) (lf 14295908548)) (lf 3309863)) (node (node (lf 14161240211) (lf 15033172008) (lf 14161240211) (lf 14161240211)) (node (lf 105015844126878) (lf 8855491114249139077204) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520556703776) (lf 7674611231267590848538) (lf 193520556703776) (lf 193520556703776)) (lf 3375461)) (node (node (lf 837756402579759250) (lf 15704883306) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 57729796874311) (lf 6125039683181291503624) (lf 57729796874311) (lf 57729796874311)) (node (lf 1630361895557480490) (lf 792724800862027814) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1409159)) (node (node (lf 801734203301724323) (lf 123159530176596) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 7449731143) (lf 82472767504396) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161192) (lf 13557497930) (lf 206716307161192) (lf 206716307161192)) (lf 1053959967663112203))) (node (node (node (lf 112160656195725) (lf 1523868) (lf 112160656195725) (lf 112160656195725)) (node (lf 132503030833297) (lf 8634112164368642523208) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951430) (lf 999880488116797460) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408193)) (node (node (lf 10256524826167014998022) (lf 1035937872303685672) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 945866985711370435) (lf 1026938371241181270) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 1876132) (lf 8781587012478017601562) (lf 1876132) (lf 1876132)) (lf 3375473)) (node (node (lf 2214846487) (lf 109962706534472) (lf 2214846487) (lf 2214846487)) (node (lf 114362699792520) (lf 7674593206973476683784) (lf 114362699792520) (lf 114362699792520)) (node (lf 132507192090799) (lf 8781442906086034505770) (lf 132507192090799) (lf 132507192090799)) (lf 15436144742)) (node (node (lf 22542605918217) (lf 125358956118106) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843418185) (lf 7305703363693911605260) (lf 62127843418185) (lf 62127843418185)) (node (lf 3252619) (lf 108864402407486) (lf 3252619) (lf 3252619)) (lf 123154363039840)))) (node (node (node (node (lf 1597603) (lf 981868287690604568) (lf 1597603) (lf 1597603)) (node (lf 129204227498147) (lf 15436071014) (lf 129204227498147) (lf 129204227498147)) (node (lf 8855446076609906966728) (lf 114358605185036) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3260687) (lf 111063962566726) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 1008916278163537992) (lf 3288473609) (lf 3288473609)) (node (lf 16577405079) (lf 9150566957436944203852) (lf 16577405079) (lf 16577405079)) (node (lf 122060489179290) (lf 8781442895090918227990) (lf 122060489179290) (lf 122060489179290)) (lf 3490125)) (node (node (lf 84122774184073) (lf 117656200593448) (lf 84122774184073) (lf 84122774184073)) (node (lf 1026932878649893058) (lf 1035953267077333092) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108016365720617126) (lf 909815092638990368) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3416479)) (node (node (lf 1318945) (lf 15302344804) (lf 1318945) (lf 1318945)) (node (lf 1053962173263995074) (lf 7453367386077380771848) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16175194321) (lf 104465416306736) (lf 16175194321) (lf 16175194321)) (lf 981894678989979720))) (node (node (node (lf 1368199) (lf 128653061865496) (lf 1368199) (lf 1368199)) (node (lf 96768634470540) (lf 1080976073238118476) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698602707) (lf 720657311219318804) (lf 14698602707) (lf 14698602707)) (node (lf 3162395) (lf 122059750096976) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 136349911859320) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 8634040113371674230868) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708973774) (lf 114359276273686) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3440987)) (node (node (lf 1270031589404983306) (lf 1117021358502264872) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 127007486189767) (lf 6493920521460625080328) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139051561) (lf 12349374500) (lf 57731139051561) (lf 57731139051561)) (lf 1035911486239457304)) (node (node (lf 1335331) (lf 13422805064) (lf 1335331) (lf 1335331)) (node (lf 114362968260748) (lf 999873891047030792) (lf 114362968260748) (lf 114362968260748)) (node (lf 8121147479) (lf 1071953475720249392) (lf 8121147479) (lf 8121147479)) (lf 1026937269984591883))) (node (node (node (lf 352267) (lf 117658213859368) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 8486457146985404858440) (lf 16040468655) (lf 16040468655)) (node (lf 14295793812) (lf 7453376399873705295892) (lf 14295793812) (lf 14295793812)) (lf 3522857)) (node (node (lf 10182981044251920580612) (lf 16107044904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 401441) (lf 1117009264277127252) (lf 401441) (lf 401441)) (node (lf 15101206689) (lf 7674638252865355120666) (lf 15101206689) (lf 15101206689)) (lf 3506533)) (node (node (lf 981886983952621714) (lf 109963646435400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 44535120437257) (lf 7674566185375712411656) (lf 44535120437257) (lf 44535120437257)) (node (lf 130857655943338) (lf 1071957877524906022) (lf 130857655943338) (lf 130857655943338)) (lf 1523723)) (node (node (lf 15302172834) (lf 131955623329876) (lf 15302172834) (lf 15302172834)) (node (lf 14966989007) (lf 6125039685380314759180) (lf 14966989007) (lf 14966989007)) (node (lf 16712122552) (lf 999913478834339920) (lf 16712122552) (lf 16712122552)) (lf 117656200593419))) (node (node (node (lf 1302673) (lf 14362574934) (lf 1302673) (lf 1302673)) (node (lf 131953275027600) (lf 8855491107652069310536) (lf 131953275027600) (lf 131953275027600)) (node (lf 1108007568553853078) (lf 7010456384819777716246) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 963882476215304232) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505183301) (lf 1117010363788755030) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 738678306798600224) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 4228112411) (lf 1008926174841929818) (lf 4228112411) (lf 4228112411)) (node (lf 58829979639883) (lf 93467615510536) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407411994799) (lf 107763548586026) (lf 131407411994799) (lf 131407411994799)) (lf 15704342539)) (node (node (lf 57727112241161) (lf 136354072559706) (lf 57727112241161) (lf 57727112241161)) (node (lf 101553901283135817486237712) (lf 882806691430170636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3514795) (lf 936853183077679166) (lf 3514795) (lf 3514795)) (lf 125352782102539))))) (node (node (node (node (node (lf 548869) (lf 131949851967499) (lf 548869) (lf 548869)) (node (lf 10920940892388331929636) (lf 131956428636256) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 123709085573321) (lf 101164465848332) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 108864805060676) (lf 3260681) (lf 3260681))) (node (node (lf 1695879) (lf 15704752234) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1117002667207360584) (lf 1466531) (lf 1466531)) (node (lf 1558297154224275530) (lf 7010483406417541988374) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260743)) (node (node (lf 14429642899) (lf 963886874261880872) (lf 14429642899) (lf 14429642899)) (node (lf 112713432342723) (lf 1026940570264436826) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427854647335) (lf 12349341728) (lf 65427854647335) (lf 65427854647335)) (lf 3424627)) (node (node (lf 10805829787) (lf 1117015864433901664) (lf 10805829787) (lf 10805829787)) (node (lf 129206509478091) (lf 792708308187611144) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080995317645164718) (lf 909820590197129258) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1106046))) (node (node (node (lf 4630585349) (lf 1080958478770372632) (lf 4630585349) (lf 4630585349)) (node (lf 837765199746654370) (lf 16107159664) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 8855446076609772716176) (lf 999876090070286348) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227925) (lf 8781587036667273412678) (lf 3227925) (lf 3227925))) (node (node (lf 9731940489) (lf 981902376980660310) (lf 9731940489) (lf 9731940489)) (node (lf 16577454247) (lf 8855464088253328293964) (lf 16577454247) (lf 16577454247)) (node (lf 69825498701915) (lf 8191210135125922136086) (lf 69825498701915) (lf 69825498701915)) (lf 3375445)) (node (node (lf 88520954912905) (lf 1026943867054456872) (lf 88520954912905) (lf 88520954912905)) (node (lf 47834058006599) (lf 1117019159881777254) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 10738270240) (lf 66528037642343) (lf 66528037642343)) (lf 3473791)) (node (node (lf 123705863954589) (lf 1523838) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336231399437) (lf 108860778528776) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 108863462883376) (lf 974947) (lf 974947)) (lf 1117002667811340360))) (node (node (node (lf 79791760533807327459983364) (lf 8043744270026546003992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719399) (lf 1026938375267713110) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 96766955749396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326235) (lf 14899019870) (lf 3326235) (lf 3326235))) (node (node (lf 10403094675) (lf 126455380754472) (lf 10403094675) (lf 10403094675)) (node (lf 104466155454618) (lf 8634103163766457532500) (lf 104466155454618) (lf 104466155454618)) (node (lf 1004422578034032798) (lf 130851950936086) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375457)) (node (node (lf 102814874558611) (lf 13691617356) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486430125394151096454) (lf 7674521149379438624776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 130852890460196) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 116558702215179)) (node (node (lf 6644097059) (lf 125358016593996) (lf 6644097059) (lf 6644097059)) (node (lf 5436465223) (lf 6124994649384040972300) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 999906881764573252) (lf 16712130775) (lf 16712130775)) (lf 116557293273172))) (node (node (node (lf 1207006482650996746) (lf 131951865233448) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16040452263) (lf 9150566955237920948296) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248672278) (lf 7674755343157132083220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309867)) (node (node (lf 85772108734610) (lf 125356808634408) (lf 85772108734610) (lf 85772108734610)) (node (lf 5033746499) (lf 8412724221582542372950) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 104463939911706) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 720662262378037388) (lf 126456320852070) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 110514274869385) (lf 828752500516749320) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826572574823) (lf 114360350015526) (lf 69826572574823) (lf 69826572574823)) (lf 14362402902)) (node (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 6494001588452941152268) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884026638398) (lf 15973417070) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 1117012563415990362)))) (node (node (node (node (lf 548899) (lf 900805697582202904) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 128658162139236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724066449) (lf 108861046964236) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 114362363281476) (lf 3244301) (lf 3244301))) (node (node (lf 927837191354318982) (lf 109963646304328) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416606375) (lf 9150539935839179931724) (lf 12416606375) (lf 12416606375)) (node (lf 12765570287405265141786) (lf 720658410730946582) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195211)) (node (node (lf 18143619768341) (lf 1053958868151468072) (lf 18143619768341) (lf 18143619768341)) (node (lf 125907840311491) (lf 8486529217773582450784) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 855771897110446112) (lf 135805726941351) (lf 135805726941351)) (lf 3424633)) (node (node (lf 10671579287) (lf 136350985601144) (lf 10671579287) (lf 10671579287)) (node (lf 120410416439491) (lf 12349145096) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856913457) (lf 891813893100847152) (lf 62129856913457) (lf 62129856913457)) (lf 119859250413579))) (node (node (node (lf 1105927) (lf 112160387203096) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 981894682412531784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6107619411) (lf 82473304375316) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 8781650087062056714310) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 1080987066341130336) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974287270054) (lf 1053954471447314508) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025195735) (lf 882787997316579350) (lf 123710025195735) (lf 123710025195735)) (lf 3490133)) (node (node (lf 6789122479188201341064) (lf 1053967664244621352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 98531217785703672605851654) (lf 6493884492663606050824) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 828753601907441700) (lf 66527500754985) (lf 66527500754985)) (lf 136348502523915)) (node (node (lf 123705863938193) (lf 119860189937736) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495237412451287052) (lf 909801898499457032) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023635) (lf 111062486171696) (lf 2023635) (lf 2023635)) (lf 1008918473160097803))) (node (node (node (lf 83572548509830) (lf 8265123213309972791320) (lf 83572548509830) (lf 83572548509830)) (node (lf 7449468971) (lf 1117015865373425760) (lf 7449468971) (lf 7449468971)) (node (lf 1531270608053633044) (lf 999900282278887444) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211559)) (node (node (lf 12013723795) (lf 14227767336) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 8855473099850629562452) (lf 1564735) (lf 1564735)) (node (lf 193520556818464) (lf 7674566195271317061658) (lf 193520556818464) (lf 193520556818464)) (lf 3490145)) (node (node (lf 120407194820755) (lf 15033794656) (lf 120407194820755) (lf 120407194820755)) (node (lf 44535120453701) (lf 7674539163777948139528) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630363545429098570) (lf 7674638259462424887334) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 117656804573224)) (node (node (lf 11476983971) (lf 13691240524) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 7305586270103599759372) (lf 6375989323) (lf 6375989323)) (node (lf 2023639) (lf 108864000032838) (lf 2023639) (lf 2023639)) (lf 1008923970718318603))) (node (node (node (lf 112711552868493) (lf 12483657884) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695639569) (lf 8486529204579442917448) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211661586583) (lf 936830093333495828) (lf 118211661586583) (lf 118211661586583)) (lf 3244337)) (node (node (lf 116558702772373) (lf 918844280247222312) (lf 116558702772373) (lf 116558702772373)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 1603336999258325028) (lf 7674755346455666966554) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 87971467526284) (lf 1008916279237279816) (lf 87971467526284) (lf 87971467526284)) (node (lf 936859236700815496) (lf 6494001586253917896712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 110620845065368920025317422) (lf 130853024677926) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 15033491552)) (node (node (lf 15503581351) (lf 136353804124246) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 7674611223571009454092) (lf 1712209) (lf 1712209)) (node (lf 16644964576) (lf 107764890763326) (lf 16644964576) (lf 16644964576)) (lf 1053965465221333003)))) (node (node (node (node (lf 1597575) (lf 10200875032) (lf 1597575) (lf 1597575)) (node (lf 102816082665643) (lf 128658296356966) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353737) (lf 8191264172823892541452) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162383) (lf 13154189380) (lf 3162383) (lf 3162383))) (node (node (lf 3288473613) (lf 125356809093220) (lf 3288473613) (lf 3288473613)) (node (lf 16577454265) (lf 8634040108973627719756) (lf 16577454265) (lf 16577454265)) (node (lf 120410684874907) (lf 828759098526138390) (lf 120410684874907) (lf 120410684874907)) (lf 3375437)) (node (node (lf 1261025489527685140) (lf 1026938369496236072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 125908377215173) (lf 1117015861346893920) (lf 125908377215173) (lf 125908377215173)) (node (lf 135255904018598) (lf 891800694129475616) (lf 135255904018598) (lf 135255904018598)) (lf 3539321)) (node (node (lf 14966579351) (lf 14362820694) (lf 14966579351) (lf 14966579351)) (node (lf 981897982156300482) (lf 7674701293364533772296) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1657386792662138928) (lf 999900284157935664) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 918844280247222283))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 1080973874214862920) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 828750302298767380) (lf 14698586323) (lf 14698586323)) (node (lf 3424537) (lf 122059347443786) (lf 3424537) (lf 3424537))) (node (node (lf 14027071633) (lf 125354795581540) (lf 14027071633) (lf 14027071633)) (node (lf 1107989973884518550) (lf 8265105231896812109908) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123710025162911) (lf 7674755344256643710998) (lf 123710025162911) (lf 123710025162911)) (lf 3490135)) (node (node (lf 828750302635278472) (lf 1080990361923141672) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 118210990497987) (lf 76974940848136) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454227497) (lf 828759099465662500) (lf 62129454227497) (lf 62129454227497)) (lf 918817895927611416)) (node (node (lf 1008894837821505680) (lf 128656283091016) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912724033677) (lf 122054918258696) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 122057602613296) (lf 2023543) (lf 2023543)) (lf 963886874261880843))) (node (node (node (lf 900803498022609030) (lf 8855464059666025971736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702699) (lf 1117021362931564650) (lf 11879702699) (lf 11879702699)) (node (lf 14295908500) (lf 7453367392674450538516) (lf 14295908500) (lf 14295908500)) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 15301640232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516145) (lf 9150639019429028773972) (lf 516145) (lf 516145)) (node (lf 15101321425) (lf 8191120065332397817882) (lf 15101321425) (lf 15101321425)) (lf 3391845)) (node (node (lf 981871590655615122) (lf 16107536496) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 44535120453641) (lf 6272613635771236352008) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 12349390886) (lf 131407411765419) (lf 131407411765419)) (lf 1409035)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 675616916899020812) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 999910180299456586) (lf 25233924214) (lf 25233924214)) (lf 1080981565829988363))) (node (node (node (lf 112161729937549) (lf 13423050824) (lf 112161729937549) (lf 112161729937549)) (node (lf 97318457409680) (lf 8855473093253559795784) (lf 97318457409680) (lf 97318457409680)) (node (lf 999917328870719638) (lf 1071938082557460500) (lf 999917328870719638) (lf 999917328870719638)) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 1080973869248479272) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1613893) (lf 9150621006130030886998) (lf 1613893) (lf 1613893)) (node (lf 15369535652) (lf 10335617050) (lf 15369535652) (lf 15369535652)) (lf 3408241)) (node (node (lf 4228128799) (lf 981901278542774356) (lf 4228128799) (lf 4228128799)) (node (lf 114362699776136) (lf 91268592222216) (lf 114362699776136) (lf 114362699776136)) (node (lf 132507192058063) (lf 12349423658) (lf 132507192058063) (lf 132507192058063)) (lf 15435874315)) (node (node (lf 57727112241189) (lf 126458467762266) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 96766418878476) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260675) (lf 891817186803892286) (lf 3260675) (lf 3260675)) (lf 123153758814219)))) (node (node (node (node (lf 106663500726406) (lf 1026904284635398168) (lf 106663500726406) (lf 106663500726406)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (node (lf 8265082710607389065360) (lf 8781587004781436207116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293455) (lf 909835983359918150) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 1053954473460580428) (lf 5435957257) (lf 5435957257)) (node (lf 12819259559) (lf 981896877409255500) (lf 12819259559) (lf 12819259559)) (node (lf 120410617757850) (lf 909828289865531414) (lf 120410617757850) (lf 120410617757850)) (lf 3178833)) (node (node (lf 101715094462613) (lf 1026940568519524392) (lf 101715094462613) (lf 101715094462613)) (node (lf 1026937276696404162) (lf 9150666049822886068324) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 62129454243941) (lf 114359947362336) (lf 62129454243941) (lf 62129454243941)) (lf 3359103)) (node (node (lf 53328528744465) (lf 15436562534) (lf 53328528744465) (lf 53328528744465)) (node (lf 1053962173398212802) (lf 7674728314962298044424) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194289) (lf 855780693203468336) (lf 16175194289) (lf 16175194289)) (lf 1008916276754251848))) (node (node (node (lf 1630343) (lf 131951596797976) (lf 1630343) (lf 1630343)) (node (lf 95119165653132) (lf 1117004870257147980) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134467) (lf 6494001592850987663380) (lf 14430134467) (lf 14430134467)) (node (lf 3195163) (lf 13959495760) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 1409064) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 9150548947436481200212) (lf 105015911276699) (lf 105015911276699)) (node (lf 8265145767599913156766) (lf 8191291199919214952470) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3473755)) (node (node (lf 10404368998033136959498) (lf 1117024657037197352) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 127008023060679) (lf 7674512142180183867400) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 101166076461092) (lf 66528037642313) (lf 66528037642313)) (lf 1116976279532273688)) (node (node (lf 2617548835) (lf 116561923440716) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 7231790286609372577804) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800679) (lf 12752191550) (lf 8523800679) (lf 8523800679)) (lf 1035944471588290644))) (node (node (node (lf 614411) (lf 123155772080168) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 9150539933640156676168) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 7674737328758622568468) (lf 1761367) (lf 1761367)) (lf 3162411)) (node (node (lf 86321931657363) (lf 16643981352) (lf 86321931657363) (lf 86321931657363)) (node (lf 175926021586976) (lf 8265123247394833252438) (lf 175926021586976) (lf 175926021586976)) (node (lf 123709957996704) (lf 96767358402586) (lf 123709957996704) (lf 123709957996704)) (lf 3424615)) (node (node (lf 88521223397525) (lf 112162669690956) (lf 88521223397525) (lf 88521223397525)) (node (lf 57729259970569) (lf 87970057289736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772237994) (lf 104464745218086) (lf 15772237994) (lf 15772237994)) (lf 13422878792)) (node (node (lf 125355869642914) (lf 136353669906516) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 6272613637970259607564) (lf 16040730831) (lf 16040730831)) (node (lf 69826438225983) (lf 114361558171728) (lf 69826438225983) (lf 69826438225983)) (lf 1008926169741606923))) (node (node (node (lf 1433745) (lf 14631010394) (lf 1433745) (lf 1433745)) (node (lf 131953275011216) (lf 9150639012831959007304) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076798001593970114710) (lf 84672461881366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3227973)) (node (node (lf 10268893331) (lf 1008918473160097832) (lf 10268893331) (lf 10268893331)) (node (lf 55531042054213) (lf 8412724223781565628506) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 6494001599448057430048) (lf 61029942616135) (lf 61029942616135)) (lf 3506545)) (node (node (lf 6375596059) (lf 1053962171115716698) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 7010555456314998652936) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913796814) (lf 108863060230186) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 16107044875)) (node (node (lf 26940786647049) (lf 14630764634) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901350691461298454544) (lf 909828289194442764) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3383707) (lf 122058542137406) (lf 3383707) (lf 3383707)) (lf 1117019160485757030))))))
set_option maxRecDepth 524288 in
private def p31964 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad231bc7110c6d1b4638886d88d331c7434c45f38e1217ca313c7090c4d1a3638c8f048cfb1c64346467b8cfa19ea32ec67d0cb918ee33e863a8d9f1b4436746c18da21b0235bc6d10d6d1abe36886ae8d3b1b4434e46e18dfa1baa36dc6fd0dc11a6e37e869a8d171bf434546c58dfa1b6a2d6c7210b591b0e39086e48ce719cc37946a58ce61a92141c6c5050519c636286f08c971bbc36145f78dde192a2d6c7030b590a0e3388282802317dc00845f38be6004238dc0350e353dc60538f0a9e4f00e47934e71807e39c20f8c03d03e10d1e01f834680af00e402b410b8076042a1a4c03f06910d1601f83449d2b0bbc74a466b813a19aa7a1c17d006a3d0a1a5c03f06953dbe26184c51edb10f424f4f6b830218224bdc4a912f51a5633986948c7b1c6431e4f69817e043c07a4f6780360c827b2c1c903b93d8e19f847a9e470d547914f6184c61622029c03900a518762948eba80f3187403c4f5f87ba023a314c0db0dde18a2340c6810c013c6e78d815c9ebb18fc3414eff9d52147238dc24b1dfd1a3e341871b0d1d185e12b808e8bf300c403c86170e32180402480050bf13d6e13a808e9e2701e478980f69eb302ac7abc03d04b2023a7aac08104f917c604e83d30a0617c234fc69f07f9188631080789e3300c408980f69cff132c73f45f1840a0d6401885f09e0b185c03c45f98bf2079a382c71d0e0a16b2012c03103ea009402246558226026c0fc82470c11009e018802706be011a319c4cb07fd182601886090d8a19540f2800b000a3c12304c0310c1218cc78c4f538c5e1902333c6c50ccd19fe384867e9ea307747a7c1cb04791a2633986889e9b08d47a5c1cb03b5186630c80789cff01e41ff8e7f0c2d3d2609482ba9e8f00c40498063008e3d16302860e9e87030407a4f41885e12942444f3f894a2c4a79ec25b05a93cee216844a841b01741064f39840e196c38946158d4a19cc30a46138cce1b143094f37815608dc13b4f35815608dc039465b8dfa196a027c07d0106013a777c42d1ddd17f62fe86ae9e6716e42ea4f318e461aee38e86ba9e5f133c213c4270bad1c3e388870e9e5b1adc36887288d531c743544f2b8b8212a42f24f298a4239b20b2c0a902c91c7e390871f1dd13c9e0578121009d3c961ef808e9e3f0fac2614f0f814e01ca32fc7190cbd194638486508c0b1c24302466b806a07e4335468585d60f02335c0230089183638d860c8cc319ac138464f9cb61b52107c05d006a070c78f820f0c9e186e38d86608beb186c03c45f180f2185c30d85f10bea18043428f0f00913c8e03c832f0c363c8638486849e3f070c0f34f1d85ce118c1994f1b803208ba78cc045000603d2336c60d0e3619b278bc3d9011d3c5678980789e233c4403c462f8e1218ba789c62f0e12186a788c61d1d3603d2787c007065d3c060e481da82cb0594039462b8e3218aa321c6ef0c8523a62b688e88c9b3c043264f0d84ca0aca785c039009d18fe38d863e9e13072c11746818e321a02783c0790c7e1c6c30c465380fa09da318c6310dde194a782c0f5008a3c0e3158f018e321802312c71b0c491b9e391861f8e3a1b9a2fcc65500f217e430f4eff8386079277ec0cd02b919ae03c866b0e32185a02ac03900a91bee39385970bf717ec37d4e5d9cba174a77dc01d03b53be61f783b89def0f9c2634e618b72398277ac08b05a93ae61fd853f1d713bce18984549de307442da4eef889a1abc2eb85fd8bfa1c522ffc5ff0e3d3bb608282b29dd701b41e04ee98b7217922ffc5ff0e16175a773c08d09893b962dc85d69dc73a5c00f4ee1899e10ac3658edf8d5611324c4c26d13113b7636384ce9db7133476cc6a90e3a1b2276bc1ab01ca05a276ac42f09113b4e21a8ed181ca115a767c42d0899389e2b3832b1c4d1c1e38385ac8d571c443554ecd81aa034c2da46398bfa18e2765c6a70d731c8435c4ec98d721c843854ec788ca1a9c358c7210d613b1616382c9051608a2761c06d035e05aa760c261044d3afe12f82289d7b0e341dc4ebb8bc2165438f87210de93ae62e98eb7899a109e38787110d95107620e8081084d3ad6215844a9d67006c18d4eb1839a072c1654eaf858e0b2c0e58ead84c208a2755c0390162013a23ec2ef08f93aa61f082ef073d3a9e47d8a8f0a762a22752cbb106aa2e9a751c01903b93a8603e808109853a4674885dc9d3f00fc1a385cb0689014601c80af024e014274ec6871d371bbc3184e99810e007a74bc1cd0b693a5601f83e106893a4e1f1839e9d23171c25e4e8f87d6023a746c0cb088d3a2e2e285dc9d13006c07644d1894e13420ddc0af007204b402741b5837601f40da4e8787ba1092742c089036d3a0e01c80b100a53a0605a827c9cff1c6434f4e7d84ba161a23ec3e1072d11de23e85af08ed39ee1ee842500fa130a739c2eb1ce513061ed803f06ca0ba41a344bd8982022c25e4e79807202cc1b580529cef063426c83dd098539d601c80b306d60142739c3b107b20e5a738c3db06d20d12737c1cf044d39b62ea84ed1cd71c3436bc71d0dad39a62d985af031e06441584e6786f61232732c0cb01aa05a2731c4070832023a730c5d51cbf178c72ec70b1cb71c8438f4e598b7a175a72bc0d502ad39562a285d89ca710e421d801e9ca31294727c42f090d0d8e1f9832b06c5) (ReplayFast.packedGroup 6 0x9ac2cb50ef83ae13b2656c6d10df1079e0f3803097a70fd42ca4bcd995a2f4c1d18bcc995b0e941d38caca1db396c2f150eb8d5e112a874c0eb02d9439e1bd8e50a1cb15842f14ff59fea133a871c53b1cd93d8e2e58f62a1c3138c27650df8a82175286ec37b090d436e1bd8554a1b310dc24f50d7894e12227d3c0211f4d435612f81cf03e113a61af820309d223ca013c0271e0603d2869c259218d23ee48588fb05fa23c2868c1d30b69433e14585b4a19b3944865c4a521931aec36484cea18f07240f850c5898a01f421150c380be0f3c34650c184a206142fa50bf8b7e178a85ec0b52177062c04750b9831a023a85bc257046242d60e58226a16702bc78550b1980e00a462850af8a7214cc53b50ad8a4e14b42908a70a1571c7c38550a98a5a392c6b685051c55429e2168488a14b14cc27890a39cd61752848c03b2121428621e9000a13f138c2774bbf874a0e8c5df509d8b2e426e2fd8712a1331aac3744fcb9f960cb284bcf31091142562f581b8a127044464c5091807e11da847c3a500c9184e0318613041942360bd80c10279422e7a28062a11304a40b64f9f8126008426c8f9f083d421e130808ea10b034c0ae4f1380663c4a841c5cd0b694206037823c87ab0f5427f832e8cdb19b4138504b87c2412a78ac1751e2a03ea760c2c11d8141fe26686c90d961aa43878451089a0d442d485d2a0fb154483dc2cf20f3082c162427f8d821ca435f86e10aca153c2d385e084f309fc03f8278a0ef0a14162507580e205ba839d07320ea237c29b8a12a0eb150429988d6a0e7289446e853b142141c603a823ca0df419c25486a720db396c2f0506b87ee3aea834c4e109d9419e215844ca0bf10ac82f506589523cac831c4cf20c31b3c394505f9e5611343558724a0bb14ec2e94eef8b723bba82dc43d093541660638154a0af15942f1505586261172829c4371de541462588398a09f10dc22a504d815a108a825c2ef068d412627586d10dd1402e80583aea08f02b403b5045876a410e175831aa0831a6c1d7503f894e133a81ec43708ad40ee1c68fbea0731aa436b84eb0b56112a81bc301075d123e255848ea06b10ac819c6a9089540c621b845a9fdb01c47f6502f80e240b60a5816ca0570414814c5cf08fd409e2e782b0a04b402c8075023862e10d422c50218952133a80fc31708b9407625185e0a0371b842aa501989e60bb418d5017886a115a80ac4a31dd1404e2e781050561404610f82caa01f15942a9500d871a1262805c6c30d2d402635484a9200f1b24266500585ee1152801c5cf020a11e2800c14b09353ffe253848a9ffb1c542eb4edf885a3b7c35e4ffb862a0f027fcc26105a93fde38685d69feb1b2436586a90e1e11342d485d69fe7068426a4ff187de13327f7c44d0896036417b8fed82de0f040ce83ef09a93fae21b84989eb709cc7ad4fe9835e069c0474fe7843e156a7f2c21f05893f8e34d86be9fc3072c1144fdf80be01641d64fdd80be01747ea4fdb8e1e1ba21d6c3f707593f667a08fd78d7a1c3c2eb4fd589c615527e9c42d091933a602f83d10d19329e054808e8d0b0e6c342839e990332040bd8ca69903320463e818319d132060c0817d030a32027cdc0b71f35329e0bf817d194d1a0610282e706b20cbc34080309ebf063405b8f5e9fa300cc23186f11d3a03f27e7c0290066025403186eb1f9b18ac3054fcb8d02011a7e4cda71f8f0d4c6d14fc589723f0e21e84989f83060407a4fbf887a12bc24c4fbd818e061c0af81549f7705540ac80d509313ee60c481b89f6f062c0dc450d8a1a16d27dac5a104f919367b8816685e30bc42da404b86b2140c02581e78c9a079a7d9c70706353ec61ed83469f5f10d422a46539d6207720f2c65103c906fe0448652804b06fc012864d03c93eb601d8195011d3eae12d82769f5313640dc4fa7808e3e967a280649f4702c47a34fa18b4609f27cfc3a100c93e762f6827c9f3713640db4f9982fa04f27cbc2d51f2b0a141654e8f83323a3a7c9c55f0b093e4621a8ef29f1f15cc0474f8d8e0e0c7a007c1e7001e0cba7c5c3eb1ee50a8615482a10b693a3e1348e8e8c4f189c3074f8989ba107a384c02101261c227c3c0a100521c227c2c6b90d8e13327c1c01d03b93e061ed83449eff3a5c0ee4f7d8c6207a2008ce9b00213dee1ed841e9ef318043354f7785d20c6a7bac01d06391a7e346869e9ee709a42c34f699d62076a7a3c12b1e153c76174834a8e37193438d4f1987d20ba41a34f0585c60cba390c3db06951c761f4808e8e3309a416a463d8c1618f409e4711815a0edc03b470980c6184c109470785da16d2381c0af024e3c2a37ec6cf09991bce05b841e856b042c2e782ae855b0ab42d882b48be3091c2f84633879218ca378c3cf1e391bbe02c8f468dd705d47b4465582ea3c62107c1750ca90126125820e806300c4024404580620112025c0310095011e0188046827b016c09e41e5806a0792034c05900d1084602e8210827f016c09f432f806e0cba031c05900c50e0602f8380865b00dc1964333806e0cca198c037066107a601a81e883cf00d40f340fd806603f207bc03301ed03e601980f881f700cc07d40f5806603d21bfc05f06fd019602c806480cf016403346e587ee0eaa109c05d04251b7e38887068db31c4436f46b58e22)) (q (ReplayFast.packedGroup 6 0x1cb62d985b108fd1a362fe844a827b04f4304cc5b0a9600fc3df413d8076317c3048359198a04f43f68c5f0e9e18241ac872d094642446dc868d09ba044c693472d807a35b2304c03f007a358c01f803b19621fb401f8da7027a1fb462f874f007e182408984dd1a2918261238c5f03f2027409e81830c111a361e9802f0306118c396809d03f2091c3468f130c02000c022474f8946424401e803b1f420d646dc8d6d0e9e33127d0c34d010e01ec20f83a1007e00f401d802f1b4e32c46b18c65013a060c12383b1076e387460790c30042182c032474f88c607e43a74c5f827a00fc01c8ba700762d24231803d16ee1fb45c184a321222ee40fd874e8fdb00fc01c87ed18be2cd62a58c5a8fdb021403d8fa08a970d5c1ac8e3e827b04f42a587ec804b07d4012454b8bda2cd483f803f0a96369a83fc5ed06ae0d6472384d70a9636c259ac03d166a0d5c1ac907f1c8e00ec26d84d71a3e083c65e507f9ad6135c6b34b358ff241b401f820f166941b601f803b19612cd671484db1a291fb63f68c5a8fe742ac79947ed827a135c8a9454b810a01ec13e450797560e9c59a4333829644c209ec54b027a0ccc1ab83590a0e1a3c3f64507807a141c6b64333866604f46b287f3007241b43f6852d177141b604380830ea213148a945079aca1fcc28385050ba61c2c83687f48667152c01c907f06661eee5d0835117710cce09e8d650fe61eec01c907f176e152c1a6803f002e0bdc18d83331d4a071c2ec4333874200e41d88bad007a00e45bb8bb90666140c3f6507f827a35943f9854b18eb0d34043807b007e00f41ab83590d1e38fc3f684250b3a42a2637c35906a6385a632ce0706be38aa2a5c13d1aca1fcc01f8e2b0a9614b43f64c63807e00e462fc7bf174d1fe601f803d1ac51efe71183611c55071e8a2870c838b071c0e285ac827b132409e803f00722e9c09e9163069a3594043807b007a00e45d88bb716ee317c20f83510a060e845d083b1175a0ccc3ff907f0ff20c643df4c5f827a45823fcc52d0a721fe25bdd14916f5316e8b180391761310667486008a030944304413da2c604f4280868f0a951d462e591548d1f0d34043807b06a6385c71f8e47083e0e841d883331c71140601e803f0a320d341ac85008a97021c041803f1c5213142e58c2a8a03021c03d803f1c461674212413d827a45dc8b1808300f600fc280916b0a9645cc68a454b81360d7c1a6808700f600fc01e803b1962358c7038e23022607f420f83a1076e303c0108fa5008914066b2834d06b2021c03d91631c7e109401e8d6d0a0214142ce8e4a8a0345e43ff413da2c60d346b2808700f600f4280835306b231bc6228c7518b6109420f83b10b160e8463483cd05ce0ccc2ce8c7704a6141409e87ff0a9641fc2ec87bf0e1a0c6436b84eb0ff10cce17383cd010e020c27e84c50986117c240868f066514068b1834d010e01ec01f803d18be3104631842503fa14042ce8c648a0300fc631803d1882158428085190ea145e675b85d8a2ef00fc6e683591bc945d62fe8eb4a2e704a40dc5171810601ec0dc4c2f822630ba8b7c5cb227545b62dc85e0a2d30e342ac5163a2d20d848b1916a9e2b094478a516b807e38aa8b4d16322cf00e401f8ba6a2cb01c41e0516386ae0d548b0c0391771457e2628bb68d1f1a3c1bf515d8c5e03ea313c6cf099d037631380dca2b70674097515989c213aa8abc35706aa2ef26b9c5c722a935966b28d729857021c041803f0076131461584c2a2ab00fc01d843508f535ce01d8cc322a6020c03d8d7303721cce6928113007a35ac8aa87329ae70ae46b9515583fa391a8a9c039176d454601d803f1c5f11dc3b34d739bc635960438083007e00ec26284c30b8e30ae21e847a968f2d1c089811518552d1e61b811119092cfe5a3810f167d13fe7178d711aca13fc6b94e2fa2a238b42808e2ea2a3140c2828e4ca29f41b4363514d8dfa17928a5c5e10dfb1bf4394514983e62e1a8a3c14b02d130b6089811518594516354845096b32d540fd8b589f6b021403d8fb4a28707f41028cfea28308c413b4b3d98922cf40fe8c3ea27f34c40fe8b68a27b07d45da513b807e00f428d5139802a0772343d10b200d181e303868706ae0cb40038046a26f155c28a513581a603240b45133845e44c614282c68d231154075467f814e015a22cce5308b10c161e283a306fe0c1433f8690a25f3a641a3512d87d20d1a349cd0503f23402338c57b0a29199e1da861385d60e5a249c49302b904f61c0856f0ce21a4a005c667027a000c00586128ccf191432186670c2208340028062a257121409f4613848a184a894c17b018203f2893c07b224b0bac00f51238236042a334c49508f9186e12581e88c33060407e426f870a3f12109c0a700a5012601b850500be15340e18049042619a430d86730c3209bc2b7512182d605bc063815ca23f1b8435f511d8b76174a88dc4352233173c2da472186e61c841bb511785fe445627184eaa227173c23c511185fa14e4275510f8316421a886c4a7221a16ac2d4854f0dce1782886c4a704fe43e2885c53522130bfc81c5107871a0efa34ec69d0db9441682184f2a20708642ad51018b9e11d287fc387077943f62b290fb89c641242a750f9894e121a87bc56309ca153a87ac071047943ce185801ea1e3) (ReplayFast.packedGroup 6 0x16cc86082c70bda443c0c581b9007a454609482b295a7158c56950aba156175a836cff720d945260e584f8a28b3ccc2e985bd13e141b6836887494fb1abc38a8f3294eb29d453e5143845e44ae042801ea247396c85e510d862a13e2836c49b088a086c83650c58aca39822ffc5b90bfe3caa861c70f1e65430603d801ea17b159c85f50af830e023a856c5030e55426e034875ea117086c0a9801e9fb73f6c88e506f8b7239b27fbd06f10e9313e12b827c98971c342e945ab9fee1aa430f844b0b56155261bcc4b186e132c627507f9fb6403a3ccc0690f3141be10d815320db0e243a1801ea0b306844064ffd839e097c1174e27818e03b2340ca23143e26dc50b89eb07f6389a303c2630b0909260c381b680930914024400b8492002a182c3cd0d01012e0fe804a813f027c30342e585ca0c12349d1430d253f4601a90c09f9317048374fb587ba43127c3c1831fa131be1228f8698cb31bc6324fa18aca44327cfc17f22553e7629090ae9f37096c85e4f898052018a247c42f091d18ce05186328de300dc37846ef80421bba748c5eb1d2118960c98624996300a46584f798312448a7a2c51f20d13c4e0c68f9a8dd700cc37544938326124a737c25f1cdd382670480769e070e6c1cc843705d6116a116c39b07320074179900104593bde114808d07313afe27285549d4b16ac2464e5d82961272718c14b1c3b126c2d982ca9c1301fc0408229003a0e62702c3eb04c6023a6f5c3f709991f5602f87d51ca21f8a2fec5fd1cb136ae0a587369af30a141574d6385e23ec2674c3970abd32ce2cd909b0bb132a62d982b299233c0c023458387ca098c2ab858298eb0fac631c1990985186e0e1861a988337646f6854d1af5304e180909e968f2d1c5c745c38b8616f42e08b26982302e405a84de8fff14d43ff4c0f8a6a14a429f8b1a94f729d453d8563150129d62b3856514e930362e685149817302c293854111e9302e47c852b14f12fd615485b48a97152c7524bad816209f259bc2cb04623aba3dfcbb90a97152c3df4b358b9e11c415948ef8ffe29cc2a088f28fff150c29f89328f9b0c0417f88ee8f77147c29a853314f11d4653990ad14dd011601080448e9311ac77b473d89e232b42cb449381aa124a39cc0a700e91cde21b849a8e63064c82c472b8b7239742f0468f85d23e02346c1cf1d7d0116049908b008918b606a849702b918961f184950985183e1c585588b0302d47ce81b88aff15fc04685808c13087c11d427b84b207c2034c03b04f601a430483591989182601d8039169118060b0807489b31b2426a43298852112a193c5ff0bc104f624084be81f3076c27c40f7885a1a32034c27b166a03dc09e8069022209ec01c80d900760c9c098832909ae03e2194c4a308c6424439d432789ba03da07cc27b06b2391a07bc27b01ee128c231915081ef09ec07b8069166a35941a6835906ae021c03d803d084a35b4347859d0ffe141472540f784f603dc07c8c7500d103e6251846321221f3207bc34d010e01ec304841f074209ec034813d02220d641ab85d90e2a1b3c637866b1846183c26a4069827a02fc13d80d9069a00ec01c873100d22d7c098817501f20f1c1948327079a2ec439e873b01ee2eb43a8862d18161ce43068ba105f600ac39b8cb107662cda07cc731007204f406c803b00d204c45af827b0e5605d401c80bf069a00bc07c8f11014602545d88749166d03e601e803916ee091c1298b8317763ed459a406984f62cd41a6808700f604f413d873109b2107c1d08039017e1eec59b80290c02117c07c862d0c1a01a2300c03904f6020c39884d9010e1eec59b915f027a00a405f827b0c0218b431280da979f1b3c33c47bb80720d343a4c66b0f75136601c84d921222edc231873b035a1d223fcc5af0b660ada398c039027a04340878b5f0c1213748b8460f805202fc0ba8cb10c1e18bc07a466b810e01ec1db8fc9083d180e6f58dd70a9a35e2300c18308c603da13dc27b22ce00fc3fc8da7179e09ec09e91670c0200fc1a6808700f61cc47c487be8c0341b406c834d007e1efc6078c0b02220274043807b007e00f40178d631c3a091c33586010c0618347cf8bf51c51302e00b83b11ce640f418d4bf58306430a5e7d167007e31923fcc03f069a1efc043807b09ba168c21247318f7e0edc632427b84f600fc68a427b84f6318a324c42b0c0b16f423286b71ff909ee13d8175007600fc0bc8cb322ce04f426b803b007e00f464881150136008c1a6808700f6107c1d08cb506be07f46548045076e180c5e7860d196109ee8b3813d069a021c03d827b083e10943fc86050742045404d8023007e00bc2d1859d0c920d7c0fe80450c02180c3068cb117ea304c6058247076233a46064649822a008c6088dab19623d143354605810e01ec1a68425083e0edc1d981150136008c01f802f0b46167430282530c920d7c0fe8e0518820112324c253022a026c01f802f1c3e36ac6748f788c0b38241af8e3084f7459c09e8f130c923e84302803f007a358c08a803901b20d34043807b007619ac098873104f63f262f6842084f7021403d803f20ea10441db827b1f913e868b3813d022a036401d803902de04c43984f138992459c09e81150136068a658c09500c9317e2e782b698b742443ec47ed863213ca3a7c5cb0a35))) (q (q (ReplayFast.packedGroup 6 0x3fb451091631dde02340458f1a9e630e0c6088f30a30b16e48c251b1862a45928cfc40f011d464e00b91e0a30b10b48f45155885a129c87c86bd0d761aac3648fef899e11340ce80d920e93cc610d82171d52082c1bc8fef23c646cc7989155230a464c4ee89e113be403c2dc86e90e1e17542938c0d13b1464e0388379085a41742aa85a7232647ac80791c1137a14fc8f385d2a32728948078a28a30b27f44fd89ff201e16e4374870f0baa149c60689f6a2ab01c41bc89f90ef6276c50f8a231fda288421691e522ca3bbc1ec841323b13cc68f191b31d520de48cb85eb233e3cc48aa905d0aa6155483684e5143945562f591e300e20de43b589fb13fe27cc8ef900f0aca459430f83ef23261bdc13685989fdf085c10583791fde45548d891f323ea187c82e86f713ae27744f089df0a6646128fac55509c628548078a10a3e727d44fe89fb13fe14cc807918523e31b0c37a51b186f217ac8cf91ef20ba15542718a012362284282ec42d00e20de437486ed0d561b047e9813b02da036422782f722ca0f641cf8017003641728f7c9f513f627fc4f9900f0c3e1bdc8c28537232546162b290fd0b2a0bdc1f79164a2ab01c41bc8a0f13f2276c50f8a23230a28842dc85331dde04ec8aa5185a3663aa41bc85eb232e3cc282ec16d02d603ac05b901b834a023a7f7c21b042e082c1bc85e9230a3fbc4eb89d313c2277c27185550dda1b843608727203617b44ea501b894e3ffc774813b059e44ca7f7c5ed0bd201c41bc905d085a406c7f791a91402138c2aa86ed0d823f4c09d8eef82da03647774fef942a282c27185550dd21bb43558feea037284c514901b141141762f4837913ea27f44ff84e30b721554374870f20ba234a8c2c9f9230a276a8f6c1ab01d547ae2168071144e16e48f4c5d723cf1c3435486bb089a3f4c06c813b02d9479617b8315136e14fc53e844aa3c701c42f684f3061e477c8f0c087073d3fb64fc8fed13b5477e187839f003e0204045814702da05ac06f81b8a3bb1c3438a86a91fdf1b3c7f751db816e05aa8d4c42d23121af435d86ab0d923fba8c2c3790bda3fb65118a05230a46248d482f70d7603643648feca3b3050c0474383870621d28ebc6af0db947568e5822f011a474e1cf91d185d613ca8e5c1cb09e9463e117801d073d0e0e608820b06f20e0c8c791cb10f5467e4e9919f13b5472e8e58888a39f16e48e6cfd72311472e443888d201e1ba4355887f239310b48df51c78a4e430e8d090c30e494716220801ea387041423b51c1862a13ca8dfc44b237b0bdc27951bb831e03340ab51b99d7226da8dbc0b70849463e8c7838304160de44438889111a403c2b286e10c3e1c9c37b888b0b72178c16b8883236b14cc2cb51b387ca16128cfd19f13c146c64fa8fa11429406e80d9188a35f1ba438785d8a35b1c342ec5099a13211328c7c3831822463a8d5c2cf02760b1a8c7c5eb06f2463c44351a99dbe46228d3c61f234b1bdc2ca51a387f61652798ca05143e288c4ed89f9142e129c8c48f31234316fc2b385e0a33f27747d089d48a173d142cb81f30a1546568ca8ad4a33b171c23a519b817209f28c7c881231e22328ccc2d30561465e2e28514a32b159c566519391ba3e8446951918aca15b453b518f90fe3e84444518d9e160dba567c5650ada2b3a55ac4a709522ad2836c5650ada28621c1cc11070641b28c5c6c1231310b487c5187889611941a784cca2ff007c14687bf888216d21c1c3e50706101404385ed0f7d45de4fa8a15142645fc4f347bf8b4a0de48bb87be9d9710b47658fd2a2ef08c42f484f5230e0b3c440888d10fe222c441917710b5461e43d828d058e04ec764518593f228145119183885a43e4765cecb08951efe10d801e8a97152c3df4ae989562ba2814c441020e40a28c0d0390e1945fe25587f2a2fb129c3f95059a0b22202764c88d10fe222c441885b1fa616e4764506d982241b41cf82eb046645e62d183c0a0db30441cf82eb09e6086c0ee906ca2cf16c4163506d86f23044754839f002e0bcc83685e90482085c037808f0bda09040379167033a443c0c482c70b6211fc440887f219a21f28b3d16703360b3c15e9178a2f7029434f5179841645e42da85b71106138c2aa86e91116216c387905ca2f327e450288db141e28845119177894e14ec3f951678436085c0ca9132a0db30441cf82eb20da08cc118916309f217a417583c1081a459a764cec920b941b6608839f05d6086c836824122e713cc0ee516b8d721b1a8b3c87f1102222c441888d10ee129c29c8e1b05fe21ea8b1c4110d0941b6608839f02760bac1bc823509f241b28aacfd31d921752860c6b91fa541b6105888710f621fc4418fd32037138c80d86be982341b41c4838500e245548b18145029243048b3915f00e209046088616a2c705b40b5849b088a45ac8af80b50c2e069407550c1a18245541c48149092e01c48b1916ba2ce09028b1d1630bdd459e0e59142a2c7095c11785c921a1457e00a8085045d455603883890296086c81790a102d6126c0658f790b5e16cc00f803d22a203aa860c3850712457c860807102da05ac24d80cb22a9458604481b8a2ab450c07581a522a9457e1c48385218201c40a481452286455600a81cb1eb60902860c0710296086c81790a102d6126c0658f790b5e) (ReplayFast.packedGroup 6 0xde4441844f21062212774c4a70d7a1c947ff8c13a3563ba21c1cc130706276a373c56d045a1b9c85f43838bd20e0a915c28522c717242da5149a29208a288bc5b10a35438e73984f29fb73adc79942cd850a0b32614d0a322290e0e2f68382889f08b42908fda8707113c60989d313aa3aa41bc89e1094e0e0c871916301f230a41cf50e39d520de41cd8c2987ca303487589d88707304c4ea844f13a6278425389df0b720de44eb84e321d6276488b8949182630a41c18071047e233c0eb90e2a22f113c1ce82f3241d43ae11686e723991b7617f911721d61b728f7c2f308e9478e1808ecaa35347bc2e94c138bd217b42278c1306f2288c4fc8a21239e2812609c5e90bda113c60991a91d5203e41cf83e5181a256c1bc91e2a453082c165521b859e41da8f1c94d129e462425391cf0d82286c39491cd8ada16fc2f051a99826113c8c99163073a007400d921aa2c730a422791e3070601c40ec823ea2ab0c0481c4c139826113c1bc895b129a253c8e789589827458c2278379182630a48d489fd22aa28228d4c5b9089e0de4614838300e208fc0eb9221235228048e688d4a44327d446991cd89c6438a609c379239a284c4e68c1313f947368e68a01138a304c4f951cd8b72488427191cd13860c04735853b11a548862dc91cd13e9304e2168c12a2c7113c1bc888d142a27fc5148a0b085a304c4e7807111c214ec8b14c138602112c35686c50d361b8460983af1faa075c030820b047d461e35c91889e53171c2da477184163f5236dd2210db9142625485e086570cac29685d70e261b6c28446b789c216ec79445ab8d9e1adc35785c1085612a48c3444f8b56113c3b8886d244f48641c2814b1c62126c2d98eaf058e13e413083b5045205ac8a88015221d489621e9100a3db125c2da47718b56255422783850b560de48f68770a44702ac2d251ed850a1d544ad886d0296428471882c71296082c13082cf05a63f5404786e11d861c9c795894e8ee30a1490c88830ee2052c71882c704c20b4c8e9c08f22a301b40b591ed02d944462e5833f08e93bde29c91168d3b0ebc34e84ee889f16ac2278e3110d9382617985b4845b13942b6854e83a73bdc704868d045a052c850816b071e3a6424d816d03a616bc0758f7922a1113e22785ab1dee474c704820b24120de44df89db10f6275c116814b02d6138c7ea838f07b217a40b686e90642277c07581270da244441b789aa889f16ac77b91d31c12082c1bc844f12a9487e214844c889f25444a3886d06023f540a5816d0dd2126c06c86ab0852113a77bc01900363bda8e9d1d301f3007417580f8a3a70e648e58e98a23b00ec23f45ab8bd216aa764c521223916ae2d58ec923a617b444045ab9d92474c44385ab1d92474c904888b111a16e42eb870b1cb60a1416582c5092e0b3c79585e310fa15b490f88849cd713ac7358f32a4431abc228521f8b9a11d290ed0f309e53e5627982eb1f2916ae2d58ec923a6086c90c8743243713cc8799104a43311140a9849aa42f0f641cc521589523b822d5c5e90b55484e1808eb48b570de476491d3041621ec4458887111a16e443c8883060216aa908c5cb0a29483e1429082a41b283c905c53b11b5482617783e10731481e2d982c6a3a7052c24d8e1d088a0bcc10d8f959d320e62764c3831c6230a67648c291f2a022c8e94f9590f60e0c7ca8ec9070642046148ea906f204ec0ab801b073e0f94903823d07820bdc18a8e830a963b2c4d75207876a169479a84faa40b055c7ca52038276122a900c18703160b228ffc2d3058947f616990769d930e0c7648f94a3f7077411d4ec98bd230a409d887b06f23b228fcc2cb058a06440ab51f79eb6007c0ec823aa1030ecc2d1823c98530e0c1c483851c3a05440a987431eb630a400f823b047a07341d982c504d21692614cf5b2102023a60fc2f301aa3a641cf4bfb983e2fec2c98c28a3eb0ec41ec8455087210dc1cf51f3a3d645928f7c70d0d7639428f5c3d9084943362a2852d1259085610a9193043643348f4ce5308aa115c17580e3003d479e18c8454a3cb12ac243518f8a6614e44dc50cd843608548c98e532199450e1cf83d90781433610d821523263aa4779845508ae0ec4175839f003e020407080570a9621da798c457018e007c17584549d3f006c1cf4c1189522b8210ac43707120e1424d8c1122be3fb40388149028a3cc48a181cb042a4344120808f1d3e02c405c908b8a9626427fbc6e90da244527f6c4371fee126a798d15f06264594207808f042a450a777c3fb09a930461c4814b0e86422a3d3c0690f4d0e0e6088ea9070601c47988eef231e47740ae816d02d6067407581ad023611dc7f6837913aa274c86689d0a3c317442f751df84ae08ba8eec019003608bc8ecc08d073d463e044808b231d475613090e983220b5282ec0b300a53fb610583791fda47544d0899920ba269c80791eaa0bb01c41bc86ed20ba1b04044808d1fa644841cf813b035a006c87451d59fda17ac4d251b3803603aa8c5c5eb144146160389163a3ba17627f6d1d504160de47f691f50dda1b044d391ef2312266a777cf31132a30441c18f3100e20de47778999230a269a78dd11d14393bbe2f68eef04160de44cc89a722c6475478d51639faa1bb48c5899a9e3717a45094eef80e20de44fc8a230bd2)) (q (ReplayFast.packedGroup 6 0x49d2486ca5d0a8a243238ec28b0589012e279830f0096358c27a8eaf0b6616c4187871ca23b428421e85cf219f16d4615926e9ac70b1c164828b25051c762da82bd24de020c0428f9682cb03ac93f404b82ca17bc279830f0296050c94984f500964a1c1c192a5062a0aec14285cf223a041416282d103b600546b1859d077a11dc036871c9ac7145c23b8d63219d4a4e31284c3011a0f741f584f5219f0ef479b85a480970594279830f062a012c94985cf219d4a364dd8a1b0a62237a025c5ef250e0e0c0b284f3061e4a940a183150b6613d4162909124ea06f40e4804b077a101420a82d1011d012e2d985af00da058c0b082131f560acc2378d77189a341c5c78d951b9a355c6f2824500460454025512f8a5e254a88ec2932541433e0a390cf225e447493a416582ca4a1c913814b249213149368385093e1114043830f003e16cc946526d87ba0e141dc5227a44e397291cc3e30989059625e928709e60c5418785ef24720a140b292a5213649b20b2c383061e0a1495282cb028e057c0758165253b00e401d8136a47313cc18a830f250e4a9491c909b24de49b693a82c5052e4a8a91cc4f3061e4a9425e92870bde0e0c18a828523fa0b2c91c929d02ca49b43b75239a50e0c3c95282850596051c22391fd097a0e0c18a909b02de059493a9239076e19fc08583490a962d1c41652a5a3964a0a951c019088e433a950c03d0d1a4a7e93782c4a5074a0c93a529d82c206e420a83bca4db04ec01d80390262058403483bd0f361e741f7928a82cb0a14187926d24ea3a34867929d050a0c3c93a90cf02ca13d48e5929f058a0aa409b529f9d5e058c73c83bc82cb06940b281ab02be0ef493b82cb080a421a936c285062a0c3c93a8019088e16d4936929d852e472c162526d850a472c16282a9026a49b4029529b816e3baa7b5c251022202747b552999bc6379c6508dcd1aae36546bb8dd50306012294bc10b05594a1e2799287086e36ac0a5849f07c6498a94ac3f707f626a2949c4f522de172c74b9274a523288c25389f89daf039476b807702d94a1e142923d09e60c5c18c894f250e04ec947cead251b472c1655287a50a251c4a283f3251a278c4f5837b250d4a364a6928b9e8212947c2528989ca158c2a85287899a45ac2455285a50a27fc25289f0a50b12a425389e2a48f0dec9235283810a08a2940c2bb055949fe93482c724fb062c0b4527ba4f614fc2a088cca4f723742a289b8a4f315042978a189e373ccc78d5277a4de0b1a93ad26f003e49ce0a38eaca4e334346fd84cb1bfd49be145828d003d49b60d5816f014e04c2935c2db1b6d49a60b4816d015206e28a1d143077d499e0568424a4cb095c1145263863249861758398a4bf15948b6525d86f63e8292dc53f0bb149662528f851ca1452e2e0914aa4af13942b6907d217d1bf625486fd22d9495609d8e66a4a712ac8b65251a13a3cca927c1ed249b146c28b924b87d20d12924c08903323b12923c42f095609fc2435245862e13ca921c4ab0bc148fe74b81daa47704ec24651e5885e47928bbc5c9050a0b14163868d0286051c8bb520d81b247660ce8168a327171471883850d1a181c28b45998bbe1662871ce31244e074a840c2eb0739309e21a919c842b17b410a42538bd2288210ac21524760e7400e91931f2a0e0c8f48886842b48ec7ca838321c627e45028955042a288c253888707063e544aa9081247617a4510919300e243d48b2823f0b3e09d418991e9241a014c0de81c9184e35c46c68bbd1c9a094c38451ab81ca1172871d23b21c60e0c18c8f952356459444351ab8632438c1e091ab23b2490c1459244a4770e0c6d588871f2b17a47ca4c11894e30428bbc2b71af20ae40854f958bda3e5491d839d05e645dc1bc89fd141228a425390eb241e286a91dd1771f2a27f4504838323263aa41bc8a29094e48ec10a888b00e243d411f859f23d207248758519143548ee8bb895895db12ac2538aeca46b28543738a0ca2ef0e0c7ca9177073a488617582f308a945de1c18f950bda3aa41bc923500320074145839f011610141f2923b04360b1490282cf00e21fb48b2823f05ee0c4c0eb81c90a32446c91f85b9244245dc925909f14061b4477451779366235c2a29176a47f28544de8a1d09c616ec91f523b9f2a48d400e839f07ca10141c18ea906f221b4923895b24920bdc925923aa493256c00e839f07ca023475483c1249248ee926923b12a5493686785cd12a5491e9238950a497138c1168521209149261bc86e7059e11740b18ec4a48f00741cf840505160c648ec83c1248b0b2c0b1845ca46b0e0c7ca919323d20e0c7ca9193248a394c10a924709ce48d422a52479106464c72991e6a48b0e0c7ca919323d221b2756c2cb1d5a0b1a921c285063203e48ec839f0596051c74c524187e6133291fc5391cd9476607c91d9229148f6142911aa47716bc0f6851ca4730a2c841523789562b9a91ac2eb076a0e7c11f808b23ef3a8c90251ab8632438c07c83c1073e02040394fed886e1154175831c9f2b46ac7ca83831b5621b41c184371b56126c77983850712054490c8fed213647da7cad1ab070636ac436921909ea07647ca432b89ca0caa919c5cb0b6948c614282d1058948be1ec922d87ca16928d5c3831b56222c1c18dab111a0a141c184371b56) (ReplayFast.packedGroup 6 0x4692855c2d3011d3f667ec8958a12f170432285e09d870b441698ec29fb317ac0254fd78b8212ac21790970bc13cb604084c69d87012c0a58ead1d860054047838509623972762c2ff14b5100e2098403011d012e96a82850095304e0a582c6925712ac061404b8096253a382c53b125519167968466897710b4061c70d0e161aec72d8c130911012e4aa84bb0096030c3228ed3104a06844ad85b9094e3cba322c4bb0096256c2dc84a712920a0c16782c702763f5a141c5b92155030e25d804b09c61204942895b0b72252c7ec842f1d8a3cac09d87230e4a3ab438286b5037a030c23382830c8a42327ecc2cf058e297609d8fd88977443c88d910f129a29740a5843d21420b1c756849f097612e41688015003a474c1cc510fa21e256c4a6814b058e0b3c4a5894920ca48348a4510f929a10dc97450ed86f63ba2867c061075d427e21f90828097012c4ac467d8cfa182a7ebcfd7214d3fde7fb84009253148429d8928a13347642674ef9894a4a2c77c86bca0fb106c2d25063a44e427a803c3250a29192e87686f4895b01e432584ac9d8b170421784ab212e179252ec01924e5012e025894e82cb418c2f2404b80964afa08dcf2b05b2133a025c04b02ca046a1ddc5a90911059680389548097012c4a892bf12aa256c08d84a71aca05942e3856514ba0eec7bc8ec50d76243409d907c9d8b1bdc391859705ae179a1ddc565094e20940d08285099e0eec364813b1d8929762b289491f223ebc52e8944a0fb171c14282b91dda1a34165411b823625324bdc26d12f53de629b88be94bb0c3452e926f20f93b1635d90a694bb14d48d1497b8a6e165a1ddc3bb059616d406c820b08524264200416582ca04ec08d895b129a252c7a086c10e523cac1679176908f17042b286e7a29e133a0b2d2e502c91aae253897a8d03129c254884682cb0a140b243bb82d249a4044818b1d890596915816505961a34757811b097a01541dd440189c615421ddd285176e35146b581f5117d059693f811b1d5a007400c844708a605941dd840107710eee93f811b1d5a007400c844708a60b1c165801505a60eea2c1d06d0ac628720b2c01d1d520e7c8fa80812319046e08d816503a7171c21e82850b6905960a592e90b5e16cc21b84450596059434692a103a649242628081057201dc1598f7902d5046e0a592e70236052c02592e3086e110c18f8583249249b4262458382964b8c2d98ead086e11148a882c7059e0b2c10580150852046c025849d06f20e0c8c983850b06109488781690d0248d40a5849d01b20de47ea86e90d56113437346819d2a1a0208dc14b219e29742e390a1087a12e424f9209073211ec00d82eb25421a4408e811b06de411c0b54a5d8296012c97485af0b6610dc2218ead05960b1c0b280150d1a0984950832103a6492452e84c505720f9c159811d06dd074e0a581d309394ba60a59001093e492491c416582960592973c5c7214210f4615849f071249bc2da50cfa19e4b962e492aaa293256c82f894a8dcf27844ed86e713b1433e0a59149093e400497183890b8e433a8a4c43722914b8e0a5849f20020e1492484c48c7718ec36952e1995a166a343c3fb0d0d4b7e88591a4a5bb06ac05d52db823e048c0b4416582ca3ab296cc01901d54b5e1f28e09073d467e200919ea10f447c2a743bb873e421c036840f07751af635e90a6a5ab012c4a850d982964362969c14b24fd4a1e0578056a44f1ae436a50e388f211ec1f384c2a083410435f4a5da08e3d7c0b543ab81021312025c3ab02964a1c02590e3244e128c6b28a5ca1c70eac0a5928721c54b461fb89c09cbf397c2eb4fd98b7a3f6277cc2f71df14b3e045841e996715041368cb2a59b4ab426652cb80862ec2964c0b703724b1e0458422a58b0ce428a52c3887e0cdc17a43ab92aa0eac4a652c18bd227ea8c3c5970dee4acc37a43ab8756253a7c2cf85090d0eae1d591c1230e401c95fc5e912ad4af61f1839a87570eac8c352bb887e16d295cc56524a14ade1bc8fd2a56b0de417b83b8a567187c72d92568757253c9438949075613cc17b894d085a112c35386b912b6129c4868d65027629721d5c947250e0eaa804d0091d690eae4a7894d12920eac4a252b185f60fcc76d8f3a8d7b1af43558f3aa55f12a48d052ad8d9e1bfa8a4c14b2291230e13688c2a5570ae42ee52a985260b12947c37b21ed059600c8164a29316cc2228164a0fb1bdc37a861f1cb617842f385a720f9012e94391870096052c871d28f21c645242d9849f01f24a9e1f18398a2930b2c163826122914a9617d8eb4a51f13cc947830b0b660a2c1468e990732127a871c14b21c61272951c43d24994a4625190a0a30f461c4a651d9827647628c3c04b250e253c4aa894912b646f479d89470d4e0dec8c3500792b649744a345f38b96401a106c33f06e907060e085f30cc60832932c1cb24c9484619f9210a00f0cfc28d43ab885a0bec1f983ab1e760dec3549291200d1ab621686ac87570bec1f983aa8d5b0bec1f9837b0757112c1d5869b0d593ade75b85d6a3130dec8c452a182d205b40548076a533041462f5293885a399a941c3f724eb15942ca5149a29208a48e7c01d0635435e1bd91ce9ac7128c8e6490d885a435a478c90d0a5a14bc47843d19baa379c1e8929894bb13cc27a830f1d62)))) (q (q (q (ReplayFast.packedGroup 6 0x328c1078d08a5bb0fcc26a4ab589522b92426cab51099458e15d885094af13341f989908feb12f43fa84c49473295c2b68a548a03027428047f5828a06940b446598b3e08ea182d1cb045d071e32c85730ae212cc2ab821d043238742a481c709ea42dc11a85e906091fa63fa87e9094a1f6a182c4f30eb643cc96e82bb25c613cc0f88a390eb643cc8b192dd0576300c6ca8dd51aae37345c780970a06008418252e39cf20e046ea82e706ce373296ed26d011e013420d92dc947328e4279526d8282037c0d281669473379451c82bb0072013409581bb21e6023c0a08166a2c70c2c01f834b21e6317e2e7844125c528e66f282bb069a043493641c78cb217a4259821d038e1986279831121361976729865d003d071e32c85ed0ae615c42598557043a086470e854909e613d411a81f106360ba417090b71d660bdc2c58661124a28e420f807d016e130c0ae816701b203ac0e38c5f139a28244ef89fd1376458c95841c78b72071a51cd2fd07020aec979812b0a9628e297ec5b9150e0e066018d951baa376c04b83a5078a0e02543c2bb038e03649794925924a25045438531164d24964788e551e7624942978b089cab1abc38a89bd1caa2382979c16f02da06940ae46619ada308c6dc8e2b1c7200d41238059012e0f341c083a51c7e39e420f8bb900fa02dc0fc8ff91a4e19840bb8e00838f175c0e388f098bf04148018477087e0d1a527cc75098612f40cb8c5e949b040c09846bd949e293425386bca5db06940cd4eed8b9e3bb207bc5d913fe03dc4f052e980e20ef296acb8f008a300a924c5b3055d28b651784ab1459458e4fe84ab13dd329641a84ab106521264248ca490a336fc9248d948cb3196427a484f84da2352426cab709562b02424c11117311a06340884f0956212233ec851094a213232ec0e308ad196633e84b3046a196432e85c525e5451606480cb0b69197625982190b0e196433e82350cba031c06f85eb161605aa32ec4b30cfa08d432e84b30cb219f411a816d1ff7034c8b146598cb2387496a46598cfa12cc11a86590512172497e85b49617020404581b8953b03542da465d81aa05b232cc67d003612cc11a8e1d0aae087410c85611bca0aec14480ff01be4c04045857b07be0fac1f48ff903e240a415b85af0b6e126432c84f308ae43fc18d465983ae3fec32e865906e9197646f92e9228a268a32cc0410376137c97482090cb2197472d871725da28a45858a9ca5d349cc97489a2a603037c14480130b0e420c06a901b02cd4bce97e92f2a5ff014c0d58054a5fb035497dc0cb02d94bde0c684c4a5e716d406480d302d9406e0d5901aa243062c16a467d89660874890867d003e2fce2e6913a8cfb448427992f70a1e1c1c14785dd25e6387425982190aae42dc11a91210af613cc00b830b061e0bb497b850f0e0e0a3c33e927b24e627346c98d91074a2fca979c5491c3a12cc10c8557216e08d4890857b09e6005c185830f05da19f497b850f0e0e0a3c17482e125e54be60c68168a5ef0ba497ac5cd0a354bce6ec8dcf1b32301c6ef83cd012e0e941c0467da5e6107426b849887030e0433e8066a5e71074210807d25e147a615b82af0576040c091811f02ba059a890c4b3046a38742ab821d0432161c040808b07be0fac74c83e909e60c2c176831100a612640ae912123d2043497292e70a96302c47b8a770a5e2a0a973c54b24db2ee43778c22a3d3022c04080eb0372059a890c15d224205b40d680ea896738742af83e509e613d417581d9096615c42ba81f10bd247a41cb859f047a1d6c035801f011e0524222849b1d1e065c0c6816901be4a028f4c59f21e912ce27a81d909e6157c17584b307ca47a493685ef25ce17142be913b0b6a007c064913501a605b424d818d194d4b9e259855f09e613d40ec91e90bde0bac93683e50b0e0214044801f0292126c26285c725c70a242da51e985d60f941cb866721ea097413e807b016a007c83a80c702d512ce2af83e51c3a17b497181d925ce13cc175839723d217342be913b096547a62f684f305d60f941cb926d0b0e021403f801f0292126c25784db09ae47a41a58169220a037c90644b39fd2007c259814900d605aa978cfe9011e01ac89044b3811e0514259801f25df111424d5145a13a4512974c26d11a2234c97488e0a52f0aec94b52ed8baa3ccc2de92eb8b762be2974c4ab0e554b9e03890f5071a097413e807d035e4482971c23f047601ac12e827ca5ab268c4d28541119549b61f285af088a007c042913b0b0d387610f855b24da052c70e82c904d206647cb526da4da087c2ad855f07ca4afe8e88396a517272c1f989b8a4e7289413688dea4db087c2af855b00e243d41c5823f04ba167c0ec827d00f602d400f814702d5492616d8d06a0d701ac11e4b0b95da178254ecb0315ca2a745868b0b095217048355235a00239742218398a2a3159475d4fd9809617b47ec50c5a2a2415a7ecc9551fb243144ab52278b96145a906cf0b06e9474e10591d2a0a3052c24f4ead809610dc0a58ead003a4142831d0631ccd47662df8af6a0a336ac828849ea3a70de42aa51a585760aca8d1c2e90691464e271854ea31b148c5924a9b86f62a6a8bbc5ed0095454683d8400a18b14cc4ad90c505ae4ae28a7c5cd0a2d3b161808ec4a29312bc850510f8dae) (ReplayFast.packedGroup 6 0x2e121e8c8c707a223028f4c405245903de07b92fca25b177c6a24f498cd64b8a516cf6d093a24961ee84c481f305ac7a4816c81ef4b3c00b896909ea13cc07c910515ca2bec17b83b1071a076c7a585a5039215842b8912d26060b3c1628a2d124a03da516c2cf064e47a498285cf02d628b497f854aa60b0b3c0ae807d030e014c0b780eb2532152c51653039abe256a70ace150bbe3862967d2cf25fb012c4a152a38b5e4a8a97cc5a307794bbe0a492eea5c710f488c5223811a488a12bc25704ba156a967c59f09ea3d2c2ad526b89ea15c485b855aa4c701f4967522f831e042a645cf4b1915488e040827695f707340ed4ae58032076a54dcae515362bea8ecc6b91ffd109e2dc8426985f0e7417584f896832d2461d8c2f1681322e2ad855f0ae603e41cb4b49a3b22d2408a8c8aa3b3043c0888b5ea2c70984117513b85e60e5a845c2b3055e065408550458b661152796ce5308a93b5e5c78d9503f2355a72fc07d1e5939562e191d89c5b041477690271c0709940f84dffa472127a2c4c2690b1137e61f383469b3f349c5dc8db9198a083c6b64d61930e16926a9c3950ab10ad615a82ac9a1334949358dfe98a70d445d34bf59f6244b42d24017802e13ca594cdbf1bc6177c6f3497d888a05244be8a6da54e127a4bec49909360e640a48e9892ef051424d4049937a2c344e78add162e1ab45944017809217b400b8319062225dc51f897d00961c4403b8571244525f627a85ed00d608d411b897d0af215dc165814317e6023a51fc5b1227649ba4bbc01706220c6402485ed12ee012c03b807b00fa02049378a3f072e25a251fc14b086e126c88d84c492ef012470e806b002e0c4418c85ed09ea076411a823712ee169451f841e92ef25dc16582c5028e0b4474c858892ef0a344bb926e947f021c32e4017809217b4822801709ea28fc11a804b14af15c42ac4a3fa08a17b42af804b00e225c680c920e9183231c46043d18a5e25c200bc0490bda005c025904512d1005e0248071063641142f6806b09ea08dc11a898f05d2007400b841f0b3a17c404681f1050a1c1c16282a907a1005e024807106360bb482285ed00d613d411b9051046a263c00b801d05ee084c2d28501050a1c1c16582c50b9e05840b18bf51d1e04e46848b471bca1a04492498f850a1c1c14b82c492f3050c16981a50206066a024c5ed009121264248c528093012452b871112f20c64188807700f601f404080a90156124c32e85a5003215c493192e31b3d25e652b804909ea076c00e831b00da263c13b8978931f13d40e4801d011a15e44c1cc0d244e0d124bcc1db003a072438882f7042616942b08a6d085216bc28d924d08d610f44bc898f1192260c51f8e46931f16e42eb8d53064d25e64c789791caa112a536c1db039a420a52bc04909ea084c038806b03b208dc4be8577083e295c188865d007e422a52bc04909ea08dc035807112fa15dc20f8a6c946717344c6c66b0b6925f62d2841f07b630324bbce99010a16224bac52f146525ae159895f81a216d2249c07f00fa0b52024c0490e22124c055807704ee0c3c046895e918f25ac2a288c692e738b48ab8e4292bf0d1c109895e92df0d541b08b8a92db173c3df449380921c442d28493208a0ed41f2866709ea10dc03b807f00fa0b540ed8019039a07244b648c78a5a231a4b6d11b1da24a5a4b5c98d0a622322249c0490e2217b42d28969130e01dc18c849292d3157c4b2cf4b09e9124e2b0871105ee084c27a81db1e96157c00e81cd225a124c4b2854b12de25b44ba897312cf12a419349659f86173c2da842912ca24944b485b911e2175c193870d0d5225dc79d897c92cb35844b5449394ae0fac0c98493098a173c74b495f8a9625121b1c95d12ce25944b0836312bd19ae143866a9beb0a442da4d9f82ba3b5c8b14d6192d216e419385d31aa71c34354896512ef129c2258976998f03fc098498780fe02042c44983930e129c4c1404989ea08d411b8049208a12cc9179262896712cc2ad4c819c9638042ef8e468cd70a2400f45f187ba107a024c4f5046a157c11b81d900920c442f8843b1ca63a64042866b170b16242d245f18bda17c41a493011da20aec32e803b007a0214043858907a129566cf8b9b03f2358251fca3f1aa608145bc4a3f83f607f45c245f18cba115c04180872122058c7b7450184ce07c2024c4f5046e17b411a81d900d601c480c831b05d2084c02482bb0a024c045c78de51b9a378c24c835919cd1406280841f07ba4402280c2130b4a152c2b08a5480930c6c1748eb305ee084c08692fd2602126451f841f07be023404583c303e20b540ae92f925b632046fa89250a0201242ef85f0809336dc6c48e371c5201246b545019b762eec7018d6f198e08142804df59b72392c6c58e391c5601246b64a3f8b4a152c2b089bd145a28fa6afc5b91cbd339e94289b08be337e45cc8d9d1abe339c2f88df4a60312f424f8145098a0fac1ee85a4a5fb0c6c1748a6d083e0f7481545f180be05fc2f852f999c635dc6ea8d951b9a355c6f18de702fe0122536c31b05d2084c8454a5787d63dbc044858894ab26f451f84a3220128fe1938a55147e29b252ac5e10b7e2952193c5b9064d28fe51f87290d9e295a971c437093e058c81e52dd83424b726acd2f924d134266ac8b911b2e)) (q (ReplayFast.packedGroup 6 0x2ad640484a90fb12a1e25384ba94b304440878b6094970a147f24a398802075c105823a8db345d4772450b89c21c8c39287270dae1b642fd850a945f1444280498f80e20efa32ac0951f11027e01a8f14801b00cc78840038226027c1ab8e9b0caa00340018fca931b02dc7924983989a2e3c0888ca092eb0224045858492e331945d08c53177123c608382b28f4f19ac4b6479f852e16d23cdd0e30282035a3ccc5af0b62035a3afc06d07791c26320862f22511af605380768d170c44279400b812e002a330c1870371107e2dc8e548707143c2da434983320b521a1cd41225a351a080c101047903de2e68e531319005e07b84f503b2198400b4051886e10ec0ae404983b213d2022cffd0202145a00bc0f7002e011427984f503b201441878383009208f408085a5080a0ec44c18a571ff904062b88579045d01261c1804509e6014418784f501ee005c139926b25f201240e3834901161602024c4f504e60764024803f1d2a0d0c0808ea8870701142798051061e03dc27a81d9002e387420f823d042e28fc1c183bd080a10542ce8983007a42ac982438389e60c3c1c191e9073e1244841441f81ee3874028804509e60c3c2d1804912ea3a549744051808a441452b84f301ee13d418d82e903b2005c4b885ed083e08f4024c59f1819011607b8017008a012402884f5038e17b40ec8b0b069208f4345823d09e61d7c2ce83b10ab10d260ec8273046216042d184b3010606349749165224a0c3c977839e80a303dc00b85ed09ea071c028823d0ebe10540dc8143031605b416380c901d50146139823124021602024c045057603dc00b805109ea07640e385ed009208f41a4868b845e0e0603f91608693005c02282bb09ea071c2f68b0b00921bcc2a484f3220a0c6c170838081f3061c0ae404981ee015400b804880a3011415d80f7002e17b470e84f500a208f410b80f9038f05bc0b581c3818e03aa07ccb0b0de62e12028c055009308c4869859f220a35dc6ea8d5718062e3c6f3824b0386153438440458bda13cc07b801701f21e9c022879909ea076417b830f003e037c0b6813b0292296435e89de808b03dc00b8349047a09040e580450bda012420f80f70bda4c02024c01701ee01141a48241047a072c86a80f9009208bc03f826300a629640868a391849012600b80f70692090411e81cb01f21e9c10c8049087a354c2b984f326120402024c0f7220a071a022c0f7002e0d2411e90d501f204342f68e1d0d1601440a582c1009212f42088db71ad63084684804525fe2eda345c0f7002e0d244c7441195da2ad4581434989e603e408680171d060c6c17485a3251a4b9a07cc4f301ee005c07c823d0d161d7c20880f70d1603e400b823d0f3213d43af83b1080a1e6c187834905ee43540ec810d00a216742ac915f045e007c044826101aa03340698149098a16d42db85d71fa21c3447886a91e7628bc8548a4a8ebf4ba42d291e90aae3d8207cc68b002e45e407b80170d161e6427a81d90f36043417b830f06923a0c2d18d6f25d24b9c2a580f906f223c409d8ecb145e05243af801e8f3713cc345879909ea03dc0ec879f002e1e6c11e915f061e2fd400f844125791e6e345801722f2005c07b868b0f3213d418790d304e604346b792eb0f3600fc335479f81ee076400b84b3043213cc187909b003e037c83a901b0f3b101487f479ba5d616cc95e4799821a03dc00b85ed1c3a2a1c69e81d91d2608f486a805124c61e62028c16d02d603e40288ed725a91e6609d814b028e12f400f82150f3201a43cd879f1df21e72749c5ed0b4635bc74992e89a7b005c07b8e1d0bda08fc12090d504ea168c02992e91a7a3a4e1c1862501f12a1e27980f7002e38741878975131f08f486a930301f20a1498349758bda168c9748383223a3a4a345c10d01ee005c4c784f503b24c2c2f69301083e08f474185a31ade13cc80c82f71d660c6c88282e925ce152c4de85b91dca1c2c72d8a870932128c2f089750d15107e85b822f00fe0234131841ea60340642599105216e071c9808498a6174c2c27952eba5d603e2985d01906364c2617492bd8b9e4576082847a883f107c2d251359652269a6a9c5591aa60e4c080c43d003e406c0a480df020244d406b498f821a03dc00b8e1d09ea263c6b7823d1b2a43546ab8de503f64b540298987016616926b7ce8321a637945c792d503fa355a4c7c0f7002e17b498484f51c3a043407c814b257a12f44c784f2984b36ec5dd8d6f184a01160fc8044931f0a1417b831b1f66263c17485b7053a0a6c14b82310bae1c343548fd111e2112c79d842b15c614b45304fd19c72308c6b68db91c0238ac7238cc500be0f3c04b81851fa2118c8ae5309850a173c7d984f2a60f0b0494c52bda57a0e0a982c01f028e49da981c2851dd934f65c78d3d25aa07d46ab52eba1d24a6295dc5cf2575170e2e192eaa59f08fc1208273045d071e0e38558a4c70c3c2794c8b83b607247764afb853a16d2474c053026103de2f680f68d1723a447543d181ca40f207bc95b01ee13d47a592fd06c715c42ad40f7a5fa256407b87ed01ee13cc1e88ee50e261a2c17b84f515f63d2c645855b0ac20c9c2518e3122360d8a3dfc5cb0f7d38560c58493037103de07b89589bdf38546f7522d89861894463c199058d2306044808b24c6) (ReplayFast.packedGroup 6 0x16025e1c0a50b260ffa0f3c3e31f9500261d88d3c8003000400481e6978303445194bbfa2523d4c8464b7196e22e841ab8e0e96e30d3c1a98bb096df19ac8134b6d885e421a5b3cbbf18b12d665ac8c67074e2f0a5acc3a907462f021fec099074a0f141eac3fd00c50b8e17183d4945f0fa45178511003a0d2a57bc05d1f3d24660498fa68c2b2bdc29d891887fb18541fe4b3d8576409a59cc5710a2d2cbe5978d3f1ab607d45c94b2f965e07f40fb8b66965f34bc1018b7096572ce459e8b2f03f62caa59ec1fd040a2f9a59ccbf917d22ce2349c69316b22d82405cb3d10152d4e67c81fd16a52d5610181f716a92cf60d0885e96772cf459d8b4303f231125b2c0d302a92cee61f81fb16752d8e5b68b6f1a5a2d8c5b68b6f1a5a2d925b7cb6d0402080c0fb8b6e96c707ec5b1463d818218f28d3c35b1c4538965d983591c4945e621a9232a2eb0fdc26a5171862e3eba843c37b210e121a8afc3f7099a1b243549153a37a3ad27cfc24d001930fe0fe8205187d3d762d885149a5b07f410282031a593c8e01b80991e451bc63788f5d1f3d44b611f824122be185a88ec5390b7a30a2684c01b0886127c6848498a2170f041de82f706f243f2871cef3062610e48a150dd81ca41d2856d0ab04364a7a855c01f02a649da854c01b043e0a347f3855f05960f940a98396a147087c304823f213702ac03a47d38a6a1f4a826c30122293dce1f28f72a07340e44ef44d9a216136281cc30113993d5e19d847a90a73d5c28b4681876e01d233ec6810cfa214a7e8c5cd056d3f368e883988d8b09ac3624fcb85e612441cf4fc1a28a007a7c4c2af056606544b5911b02151cc624f87310931312e81c8c4a9efb086c1654f4587ea166a3d3c7a7003d34ee97084f09a6b0e3472e48c78326231a5bdc43d22752db669a8b7b16d934d669a81f903ea34ea69acd3503fe3552664c17b02fe3322646c17b02e605fc6464f43886a4af279ac4a722d919162e086450bc93c9621585c11e5612a43224f15886a400a788d0a31ded3b1e75a842b1d8d3be621790dc9d9747b41654e9b8a3e159c2df8eba9d2716bc9244cd980ba016c66c4031812600c2310c177014618826a5c263045d34de69b8d3f1b3207cc6ad4d379a6e08040fb8d4a9a6f34dc0fd8d2e8777129c72d86b907761782592ce93164a24cc49f851f12713a4e7498e9b1262149c4964e9b8a4214cc49b4e938a5e14ec2a08b18964b2c9458f852b16352c9629285371649395629e8b1e97d307e45f44e2f84d216126b7cb8f022632826b5cb83022632626a9c1f105363bc26a3c0c1027d3516240815698fb05dc63e4d4186ca1a3a023c021008d34f61ec92609a13064c0aa4cb180360c72656c837106612a44214c91815e3ee2638cf3504660752632c0b104b209f262dd269031205a2629c0cd245d2ad605781b894fb0f84177834a94bb159c85e852b116709b437d4813916606844094a3985d64a9a1ebc3d707961332404c4a5099d17f62fe8eb4900b07b40ed47f58b8e17723f4c3410a351f9e2158a7d08991f6e2dd856d0bc11f662d985b108f11f4e1fa82fd0f97165465684ea8f8f15946149193074616523e1c39509311ea6220847a8ecf42f43278f448d8b138c36286e1147213b23a9d1a70a9d1d060728ed30fe90ece1d9904c8e7f1b2439184cd0b1a178239dc03b24ee033400f47338446085c025472f830e02dc78b425f84be023a196c3cd05ce0cb2230c559045509466588fcd0dd507162ab8606805f0fec96f40258342133a011c09b0dd6008c6484011810e020c262876f004a004401d8039026a260c5768de2802300940438083098a1dbc01f803d00761ccc00885b91dca1c2c72d876709523cac8a98e291ad6330c638825108c22c0c05f8181022203d40e28f7c80231ccc01280870106131401d803900221f6415c873b22e22d02008c76f007e00f401d8039005e12a42e08d6522a638a46b58cc318e21cbc0118461022202fc39f8131033a1d043e1903d0fce133c36486c70d76396c0e28e511e823cac17380111e851d0623085c10952133c36486c70d52396c0e28eb51e560b8c0088fc08e670094042807b007e00ec01c87db0e6604c40ce8741101235942f4827d0ea620141368c9908c6369a3a0c0690f521f6c3b7803f0072396438687150d521b3c26787cb207a1f4c3e34733810601ec01d80390e8206e45a04025804a1e1a107c14b240d009606c8087010613143b7803d0076004c00a873301d604343b384a922a635946b58cc31bc604a40348d2501361fa4128820f004a36dc6a281db046e1bbc61047e989520a0c82f87c28e671d9c39987cb010e020c26291530b8235943b7803b0f06330c3a180e50e6a044c7974733810e020c262843709361fa48a987430076330c768815f0e651fa63b784a90ecd1dae3b587e91aca1e0a3f4c76b09461fa42e48c5a8fd317243b5876f08be2ad23e9ceb50fd213523b5c76b0f0e128c3b7803f007612a4717476b8ede021c04187d308be13142d885af0f0e1d0c14182cf0eb640041638a5d0ed510c605f843108cd309614187868fa7021c04185cf184a13143e94c258b9e1f6a3e9c03f007a35ac7148b030b9a1f4a5fac55707312e1621584649607141485647e985ee0fbc1b747cb8ede1fa425484a70f952bb63a084a90e75))) (q (q (ReplayFast.packedGroup 6 0x28840bb87290b56276c1ebc3d1110d05de50f845f1446122c50292af1e56268450b82cf0b8a0ae46bc919903de131446d808107ba09b413e8d9280f30434245856f08be12f45028a230ef21df42f48a210bfe3964193870d0e161c5412a88870d521ac436783d113b610ac36c8f2f20ce13341eb846702ee02fc01580a30c5201e2339cfa7134115be51f85e91442430c41e8a3f0b1627ac2458a0514461de43be8ee5064e0a0c38a8255059e1b3c4d084cf099a0f5c1428621253219cc1628c590add430e51f85e9091628140d08f2f1441421e86a82c4947f27ac51f8a21143e288c8ae8a17210e430a8aeca3f1442172c8ae85998a36166428a515d943e122c502833f237128fe2e392ab143e288c51f8a1723421ca4367883d091600945024a3f8b8e45741a0846b0b6a28fc4d0515d8a36465c2ccc2670b31448e0f78598a21f14dc46d509d9da6221a5f7c1ed03a92f266328db88a17159c28591a08917462c2458a22978f42742ea448b8bda287c5f5848a8cef49144ed459987d61612245c9a10916128c3f982cf1e66221c142848b09460b1c0a589f91256030c4f5842d178d122e2f68a1f1792122c51185eb144216e42f6859905be19dc3878bef0ba916660ce85eb144217b450f84df07de3e2a245c887144626841678285058e04ec2f68a1f091627242f58a21029627e4772870d0e2624ac35486bb0bf627ac91e89db085a3cec7e980c307461662245c5ed143e236c13685eb144628842dc90df13420a142a087130bf6166c1f7870d0d76494488782cf0bbe0b1c09d8955110e4ba40a58379091627e2887c5ed143e236c13685eb1442150451185b921be1c4c2fd859b07de1c5c33d82df033a137a872cbeb144142ee2fd8bc90b353e2e65988da9c5f413c0048fea9917150c46d4bef943e2fae2a088da97bf0f7c3214bdd9dca288a5e4c26d11b52f1e91e89da96af42ec7114b4587120c3c1df4b2d8b9611ea3e5d1c1002d1bee2b2910f2229098e2af855904c6161a325c64b0b291bbe2b387ca8cd302d40dc4665844a0752331d1230da9197e21a8455063a0ba423d82912235194617b8fae8c233bec3358c8a8c1710f480645f78b4e0846872855a8347065c26240919ea20782033c6fb0bcd000e134819905aa05ac0a58c7507d6131c001916f00cd000e134819902d60b540a58c750006019e2f68f8a800713f4747809104d206640b582d5029631d426483eb098e173c22f816f0582051c1428e2f0a9215c488d855f0cd20e841c58403078244940de81ed22ba03ac14a810d025602ec2da827908d6387418f834d00ce000c10886630cca19442fb861b17ba068c5e3400397be2fac5f78b2d17920f1c00140678dde019c30586110cbe17dc1088b57168a068e0ba81a2a2bb4c0c07546698b9e44ec334839722ba46ca717c269033205ac16a814b18ea0fac2f68e2e99570a24143921c80e708a427c9107039608d40394b9f973e0e945ce48fb979a32aa3e6c7cd11f624028b5d1b3063d44fe1788344a27b0074864c4f5063d26ae4d48301135523ee47d87cd05f623ca3e6c7cd11f5425e2b284009f9308c47a54fc3843e42a470e91f88b133d842c482c49dbb031c0ab4d71818e061c0ab4d49815201d2409c813036a341a373c4a70dcd303e267916b090d2c7e25390c909112c6625383bb1db9199e2af823f07ca199a58bc411162d24b6496851f0a5223ca496c8f50a6a24b23a8c751181e2c7c29c852d16312c7e6078b1f09ce303c8c64d338a6639825bcc4711f85189e2e08509212e3f24394810f0c4d2dae10f823e96ab0fdc2ca4b539a922d545a98b6b099644fa5b5cd3303fa2daa5aacb55040607dc5bc84cb16e935266b88cfd1a92132c6a14d71a27a48e40fa8d01099635c291ccb6109962ef289ed13d1ad148be52b836308fa44da79cc54121be09b479c519982060a148cc4f8f8ae23f9a2bac5751f1d481e18084eaa4030d0428a51ed8cd60cb24b6c28f03da25b45fc444d8b5211328bdc3c1077a0bac1cf51298362137a85cc01b01cd2c061f190b895c72b8c2548b00804f026c01350f18b5e16cc1584bbb8a02156a5cccbb71776177c5cc50bb96e20d745d3508d86f609fc24547cb8a3e13843e55087942e149c50f5027807a356a6b7cd6f1a0d3f2e21a91e69f4f0a14778492b885e24aa7cfc22524393e7617b8379131d3d4e2ad823b0ac243c2782c2f70db13bc68009051118e48e2382c70516251eee0cc84c48d2b087c2af4229871a157a039c07300fe02b475e82288c8f0ee41df80ad00e5178620885e08c8709a485d437f821a03bc5a3406580721972003c3c901320e94242813f0c8e190c34a861106fe001c03247518ea23e743dd8a829cff15fc2c383e50abd39c61c385589ab707245fc4d3d85d20d12697c3b108412f0e77881f0801f091c1e383550a062f0c3518f210ca2003a2fcc3c7069e3c12289c0d301aa0cb2000c0010bf108be163822e865b144c2da40fd81fa3a741964c458512033415282c682f305e46224afb8512034457d4d2da1a208ba633c5570a2d03ee74e80fa8663118c1984c5989fa4352318c3e906950cbe01e82a30b6a1c1c0688e53088d0b9e173832e83d307a4318912892bf16448bd40cf819e257a622c3c91cfd30fe1778e7097f31c1c00f4be9832e042a5f3c25b0316) (ReplayFast.packedGroup 6 0x59a647c43d08f1257e1e5895e991739042c78db08f3f19ac3cf4c598172109236dc3010db6481a625c5b10a2d307e038914297d742e47814bdf8876039a5eec5bf094e179244ec2e9113900be29a802e96e3095c8cd4b57886a11547a18b571e292dbe1fb859a96af0ba46fc4b0d886a405c7a188db05d21152534c0af00a52996335911a94c316ec29785d4949f0f941cb4a219d1204c250fc8cf13ba29744ec4a1784321572507c10701ad27ae009803913d528168a28ee293f3012490e49db8cd6276a4f5c0ed0269276e2e78f0d16dd272661e8a59191d26de144921c913b0a4423d480f901e068444e49a18b6216cc8688ffd1a96145a4bece371c7a30845db83a5123125d621784ab08c925ae2088b0c91b7038400f43d3816e2f7a007c1fb001d0cc61e983308a131704284483d871234223f4c18d1f511df600c897c801705f40054419883244a22e5c5cb2401011e0498046806300840184121824232423bdc25b22411de62e587e887670f641d941c587ca071212fc03d04bd170e2e885c28d03057c6b8418f831e3bf2056c0ad0d011b361f1922c8d1f0a244b5467787d6293a339c2ef23dd19b62e285168cc3110c95145c38b72170a314c2872105188e2a48f948c4314e48664601892e307a2b5ca6114d212a453245699d2a1a3c1de44d981521802155c2a305560bc20efc01f01d6077c1888f2c876b0bac1da831c89170f646974427812e19b403142e386a20b8a1ebc5af1951094e2bb833d1819067e5b88b571c0d04fe18a83b881b70c046254079921e14ec563402b80f228842458a05144604fc2b48a230056122c50284cf00f2109c510402b8056283c03c8a212416094c4db819f13b600ac507888701b6287c03c8a2109b20bdc18089c9081a0f5a129c19f13b600ac50780790ad628820cfc0791442122c50281a1107a221c76989eb144612a416c82828057122c5028887034220f406d8a1f00f200ac4ed80e5203e005a015c25313d6122c5028079144211240cf802a84a7122c50281a1107a221c76989db04a61aa403c8a21027e400c16ec429237d094e03c8a210e1a2f7206dc07914423e2c2458a05110e0b7403c8a2104a6276c1fb83fb139226dc8e08a0f01b613668c085d885bb01e4872425380f228845f5825313d60b7484e883c85bb094c4f580791442122c50281a10bb21c54367917513923e4477789b684a701e4510848b140a16f42e987130e2a17ec367825313920fdc26a82dd0b35094e03c8a210b7a221c03c8a210ba61c54367848b140a094c26a8955033a068483a80e51079094e2458a0507de0fec31489b683a71384909851f23ae481a03cc1d3142e2684443848b140a288c2df825313d617a450f857f0ace01e425184a7214227e203cc0791c91094e0e98a17144616fc2458a05095201e42f48a1f0afe159c72441d383a617a450f41d39342221c2458a05144618844ed8253136e0fec33089f9029613644e482fb2012074c4f544d9891628141fd888712aa01c4311816b141e067426c46618916255450284a70d0e4ac4507862313911886443848b12aa281431083f707f627244db80710c57414c871462194461984310848b140a18ac26646619342221c2458a050946129c6d589f88c43322c4db8621221e283a315d0bb0d99188e51185e9143e188c50b857f0a52159c72546238bd2287c2458a0507f6288c3bd85c509e6012417b8319061e276c80489eb22fe2682310c5e9143e094c33b4599895245322b7c4a7229915ae29c9109235915a625484a713d627e444390a11341094e1298a3f1079094e2e2858b04a627ac19f87f50b32146c14c847684a7122c502819f091628141298a0f2382457c4e442538916281408680250d921aa483392131d6a03644e482f712aa221c8b2807120ea103c330816c833f12a451140db87de0bdc1eb402b93b627ac21585bd091628142eb8f2f0e1a1c2c0d086a90d62419c75a8467086200ac06d86230c561baa0bbc04d00d602ea09fc4a3144616e403c40f386ee3c741ba4079891615bc22f84bd02ee26dc03c8a1f04a6122c502845f1446396438a85ab13b6221c21b867280f305dc2b78079136e122c50283fb0b1620f422f84bd0902288c3bc877d0c42131403e8171031a065c0c989751d0e347c65e8cf11c82067c079813f0ad215ac7834621936e122c50283fb107a0f7446d8055259505de03c848b0ade117c25e8a23140a316450f8621144205dc4ed8437209e414c18b83091392283c95383f7093e3a6c0c98a17098a0fac1f3919698b315bc03c883d04a6122c5028e590e2a1b3c012462986260f5e8b2895482ef10ac2458a05107a05dc26686c90d961b1c35486b51cb6419c23292af0a1203641928a170ac2221c7ae92d3134105de2458a0507ee27244aa88870342268477080d9205d01e6245856f08be12f45118079143e05dc4db83d7144218862458a051cb21c5436784cd0916281472c870b0d620c9c2b585670ad217fc3bc877d07ee272482989db08561b6479784650c4217e634485f887af01e450f848b0ade117c25e8a0518b21c8c39486a90d9e18a41fb83d713913166511848b140a4abc50b8a3f85723a2a1ebc48b140a0f5c4ed9067099e03640ce888720ea2552314c48b099a28120bbc079143e122c2b7845f097a281451183fb1d72)) (q (ReplayFast.packedGroup 6 0x180469690ad073d029e0068eab1ee2029611e8f0080c70a24770400d806e0d9c73c834d039200e4086863f048a09ec86a81f11c0614042d292e5011a090c59286a106160c54879866b017a018c0dd87030562029c3cc83c509b200342c6859317f635d464e8da101321a22006c3c5017a04341e38ca1059a0604052800d01322fda166c3c507963672031c1c9007200dc12292e51cf2140413d85a5164a43cc70190d50c7e0b9c16683cd1a3e018c63543cd8256376a166ce790d060b342d289a285cf031c17342458c7e072401c8f6506160c54879866b03b6091411a873901be0f3426c82e6879b037c0f785cd079a0ac40dd8168879b0a4c099818b1f2d091631f8e790d3e0f340958293048a31aa1e6c50f0d3e072401c8f6521e602f41b38c0d03de0c2c18a83cd0cd6173427e863f009a39e41588e8f03ce32a431e81330c8615ec3bd8dad1b4a3e1c6d9450f8d3e072401c8e79006e01341b38c0d1eca0c2c879866b03b607bc18a83cd062e4b9417b826b047a079c62f8e870c7a02f40f784fd0392143c448822f05263a3c6e58dd31bba1bc467048918b9a15c43388fc3011e49b4444854111da239436c88e28a1f07bc2e6850f0ce2023c936888a8a1f0724287822e8d3f4b947b28039039200dc026863f0b9a0d9c606830b21e619ac05e81ef062a0f342b084fd0d3e06ec0f382b1059e3a3c32182530af61dec448859324e6357c51348939932337c6d38daf0de236da448cc971b1e336c6c886f11b2d1dee59b877a8d3f072401c8f6503ce00e40e48f65061619ac879863f0d3e3bbc099469f839200e47b290f319224b9418b863f061619ac17b812b0526035c1638441111a224444986d9113518f631f863c879732840528dbe878f017402f8d82814b060401980a50d3e300c1d28dd4878b0f1c1e583c51c411a0e2c9858d1b75029e05387988c7f072401c81dd01fe43ca31ece7919790ff631f8f98848b091473c83fd1a3d09160538e7900c706740be8dfb197a33c40318c1d048a1a0a031c095005218f403145f59cf242cc75585f51a3e37ec341c2db1b6118362e68b2d12da43c22face790a1f0a4c6ed429b8b9a00e41518d5b01a2420a053c1c90072077418590f301aa029c785807f1466431a053c1c90072077487980d301aa029c73c829b07fb06ec6ed429b82660a6c2da42e78392077409989b721e60a6c54e40a7839200e41fe40379cf2029c01b82e719810ff60668ee085cf39e414c8dde848b08dc78040378392077462282670392140427e850f07fa2eb41a68367140a029c57b83c700720c2c18a8037136e43cc62f8e87065e30c465d8c9b05ce0294341860d048a2f5c11a86bc848b00a48474037861631140e4850107fa2eb41b380a715ee00e44db90f3178243cc185850109fa099c1e38037069a32ec64d8c9518be3a1c0f3805f05ce02941228c831e4217d40b88cc907d6131a622c0a7039200e476981f100fe3c2c0ee90f301fe33125d6c3ff17591a8617586a0975b0bac0e48ed321aa07c404681dd0d430c542ad839887ff0bac01c81c9224a19ac72483151ec90ff60e4803921a609640ee8ed306160c541e680a707fe2814780823704b20ff42c58bac87fb0d343508f2718622f5c1fe8cba8d430d3461e8be51a3a0ff601483fc87ff28140e48eab03ba0c541858f0121a63b4c27e82371f920d341b380a715ee0f1c0518c650b1615dc1b183990d420ffc3198cc51c8e1324082810309891a861a686a30d423c8430682e718d2195460c4af7996a0a646e740a7814e349c0dd8de48d13060457b43cd87ca0e5c4db8e8683cf0c2c87980d51465029e5028367069a00e477e80a721aa3b4c63986eb0c6a1a2471584fd1e060cc417585571466079c72340a7869a0d9c77e819d01e228140e483cd218e13f476980a71d5604340ee813306160c541498bad20ee15dc935839918e6028c0ba80bf1889029e0538f00988b1bac74e8d80814f0d341b38efd079a431c27e80a302ea06740788a050072029c785810d02660a4c63980bf0dd618d43448c451b033c0c6c08df71c3e0f1457b4f03878e3c0a053c0a704790f361b38efd014605d40ce80f1140a00e403f82651e1631cc0868c45017e38e47158d8b1c020f3457b4efd9cf238fa622c1c9224a0a2417581dd02660c5414d8c451c9216d42ad84452101281677e801b0196072401c8de503ba0a6c5024f0385ce38e277ec1c900723b82777c0cb21053b8e8a28d5a823b0474062804f02153b8687981dc9da73d94606836709e5281650284f498b3466c0468c58999b032c076444d8d521132643c69507ca3f9a63ec87510da087c14282c5059e22347f38c7d0ac2222c2dc85e30e4a1c3c643888921be216a643c86d10ea3e3c4428a6110b531f634a821f2456172414291fd1d96395c8084af396222bcc2548b2098f308742ad417d82fa05ec0ba8181199905f663c817302fa321a63ccc7d18f13ae610f823c9d0f00f400f81f1088a420a724c3e50a02184c222838297eb0f945fa4c45a1aa173433591371ffa0e746228e4182a637e622280d696cb064415f8b649b2701f404584249ae3282c25589e49a9748dc5894d2f8746153a404c4a5085e3d04404846702760674078819a9a1308547f548b9917221a429088629173149429d88b8995300e47e04c9181be) (q (ReplayFast.packedGroup 6 0x263c0b6837924751bc6038823e8d8b17ec36285968d3f14ec29088f48d130dec87d463fa2aa46b231ece1b1c1a12146764635886e18d2107c20f20a118d6008814b20a20e5493b460d8b6641422c0c3eb1edd141652f8ec514e5136600880630f86007a1e2d2ad16a906ce10d807103660bb417983be83670044982801f05824bea0acc0111c62400410d806281f303e40b740cf861a1152043c2c102b102160088071047e143c139827520ea05b4857840525d20e1c1f183850106085496740838032086c07c407b816a313a034c1ed229d00fe067810a807b2e7c598403b9b9a355c2828de680730e8c243401584da46d2009d093188d00463068011010a020c01d8039007a160400a8b41002206cc00980eb09b20aea01ec03d0bda01a201ec74d010a01ec01e803904fa2d8c01f913880d318343a68011010601ec01e80390ede06e40d08692807f06cc03486350f4a00e403d8011010e00fc15d837306ea17ac1e24635807a00e43a6808500f609f43068011036600ec13682bb0c6a35ac34946358022020c03d90948c1b00540d9801105761dbc6b284a321222bb200ac5eb002917e61678c128a47149c29145f589020e5a2abc1a109a5005600882bb036500463a680110bda00542ab81dd010a01ec01e803904fa2d8a291c5bb0a45155e3a6855703660ae43c1455797e61dd4530870d0e16187c72d87550e861d6c70e82850056495c3c345238ac62f1a289c2f707de1bba287c071048100463b5803f007600446158476898f2f3c16f43c5862a108a0d9c1b30e6a143c1e284c70ec50f16041807b007600e41e2813701ca06da287c039007604dc0d68742898f131c3c181b30e6a144c3b784490a1d144e0d9851303661cd42648011007e00ec23b83c5094603647fa4513833a4a7439a450f807600e428781368367131c3c1803b007235bc041807b021a06cc01d80391306057c01e82ad059e00fc01d8dcd1942338c5df84631849143e0d689ea89b335cc00844c78bd61fd400844bf89c2147c27543ff8b66018c11282ca879b0a1480843cb886e395a1e3c3c707962c6c29e8a78879714c42928a72878f23e4499852312710f1601c803b02690d461bc8e50869f0d3c51583f7146d0d3e1f983fb14790d1e697859485cf072427a40b3816641742888e830b490a6e9428d7113e502ce07b829b09ee02cc74582e71bc90cc674a855885cf0b9c8c788ef14e2151449842e785ce2a0c72a893e85cf1ffc477853711f10b361f08b7b1d290746147832c816700e40298081068a02cc22091ec816704ac0298081016602c403e8213025a03dc01c801f03a20cb40e78239068a144421e846b0ab6137c166823910d90b360b3804b02b90a6e1b3805305d20d9c01c80810cd60d1c1a281ed02e903de01c81c9001a014c04080f722e60ba43358175068909561a891a68203385c715834f1c7d03de006805300fe431c02a8a3f00720724006805300fe431c0ee917301ee173408082551f660a144c8425580720724006805300fe431c12a8e83016607748b985cd03b6084c187866b02e60ef496b85570479040614d803903920034029807f218e095474181dd22e603dc02a85cd04f6076c534821302560a4c1478bf90b6a3ecc06a9075058e040416682e710ce151445d42e78a8614fc43442cd998a349c6118fcf18e503de18880f685370034166829b1bc90b3602980b31bb50a6e1aa8dcc84f70a8c0828173065d091612286ea84ab0034029807f181a431a122c5f90c6903ee0c1846301f60cc2121c05900be2f6a0f3c49107c644ea052c5cf014a11ea07ec46301f905f61bd91e282eb4aec3d341738b6a018e2228062814f3d8c052c43f2389018e221801e806f0ce4289801e80672f3447d8bd1075232da006c00d039245ca006c033001a3c2c03f90c70b9a00e40e4806306ce356c05e87071ee242cc2fa829b006e3d9460681e71d0e317c1ff8e5f190a31ec64f8bcb194605cc0034037801a3c2c03f90c7053617d401985cd0072072403183671ab6020403e8f7121660a4c3068bad006e30341c18445098d00de14980bd181a0e0c06a817d18fe2f5465c8007198500ce0068f0b00fe431c1b380390392018c2e680a70bea00cc6ad80bd216614542da8c5f07fe035422280371cbe02940788175191a060c66940a59e16397c7458f7102ce158473c84df014a22c46af8812814b39e47b884fd06ce30dc12a8dcc806f00dc00690b31d563dc4785807f00fa020401c81c900c6431c2e683671ab600cc053851518be16d406a844502ce17d473c82931b3a164c05285eb0bd212fc93888ae814b3aac785807f218e0a4c8598f7102ce072412191330149090e2b88e5f09be49c4458885f0a8222ba053cf0b00fe431c2e680391dc500ce01c81c9001a018c785807f218e17346ad9145007207241b38037001a3c2c03f8081218e173403182cf0e0e029c1218d5b017a03c4306818109fa3dc475590b31cf20d342fa803301aa111428a8167226615c472f84df048a09ec16688110cfa164c6d442cd821e345213dcbc5186631740038c6084ab095460a8f87184109567e78cd11a36001c692424582ce03c4449859305b622ac2318d2480670e0c12280331f9e0b6c6234033830200cc02c8d291a06346c12a83a512bd09165f182db17ed090e89b868d045e) (ReplayFast.packedGroup 6 0x35dc30d86570d4a18cc6839121055a062494b425f9d1a2d0433e40fb85a228d2000c0b3175a106c20688eb068630ac2e885cd0576175c38586b100020d8c2b88a57167248bc12f8515187e0d946e280fb08d216cc14f89771652204a234cb8f0b9a1454192817103de16d42148e6919c60f3c15291211942341c6b780c1004d0f3e1a185cd05622ca40788469055503ee1428151013b0b4c1634001975a23ac1a18c2b0ba2175c38a86cf0576378c059841b081a0fbc2e680fb000207bc7fe808f1aee02742d08a2f1b2a37341e782a3053e32846df846305b6135452243cf8ba20aec6f185b51cd21d6c14d409d9bce14549048dd50a9a00aa000c41b081a0d342e684fd0a2e4bd46ab85790b420da4904808f1b2a2e3c76b8dd502e2027412383cf000103ee2e68a3103de03ec51ac2d3011d28c614282af05660b447d648eb81660cfc2e6874d11d624762d982a308fd23ae61b874c91cb357c4d347d982de21b23a6c5f301650d0e2dc83428c0b1814301c8e50a76291a1a1c5bd05572bd429d891c81671f645d680b31856180c2bb82ab0b660a241438343097a13140c98455115e127a1a1c2ab0b66180c2b08c2b01661f641a18455061a24fa155c60317e6158415584a3064d0aae5d686030aee1f642e682ab227e180c2b08c2b01661f6497a81ed06861dac22b8455061a236a1a1cbf314be0d0c1934603985602cc3ec8bad0e9a16cc1428c4b1eba0a3c74a8a571342180c1f38763897a13140c9849e8c073fac1a18603146a1514475474d8166173428b81ed0ad71dac2da42ab985602cc3ec82ab068610dc841453991b6115a155c5d10576378a01fc2bb0562065c01f40b398021f645d680b30ac22fcc1938c2b068615c425182ab03da2ff410a82f086872fcc2b585450a72304449342f180c61262155c7d90b9a02cc5d68577227e4bd207dc2850ec502ce2e687d90166145c615874d0a2a0f9c1a284c505560bc403e818d00a60a3c09b40b38fb230ac3a6810d0b9a13f45f98343059e0a0c28b81ef053e0a941498ca1016637342318bf701f502ce74a82f1227e0cb40598081011604d409b82d51d1a39740db4343975a2fcc3ec874d0b9a2ca48a7828f181a0bc45f98e9501663e041a285a52446311c5cc83231bde0d0c3e6835f046214ec1628a308e9b1f645d685d1057617b43a68bf314d6128c25e8283059e0ccc5fe4a6b975a1f642e882bb186617b43a68a6b17e61734594829f054a32845fc82f1189d2fe62e882bb1bc637342318bf8989f3a547c08c479f1a0ee2535c5cd0a32312c74a82f1227e3e0415780810b4a4ba47d547d98fb2128c5358561064e2fca535c5cb0cd61f642e685b508d614523a6c1b51a0e202c29d85450e9a29aa3ecc7d918030a145fe47d9986e1f642b085cd18020adc1678d5f17e5300660a8c00988b0b4c3d2804a8fb3489c62282a30fb131169138c3783da05d2274c7a510d90d0e6f78b9909d20d0a619c3230ba20aec6e287cd0a7615144d94c2b8bda2eb2238c4350a220aec23845118a222cb408482a325c63c7a238c471033248f416a4c2583da172c083801e966b14646258b3488e3173415782ad08e2445a610c5b9094e3ada60ac46f25e93006286910097fb264429c899c97f715dc19e851897f326b45fbc53913cd2fce4de853914292fae1bc8fea97c706640474195832a00fa0d8c1b10c852f6e08380a497af12bc91244b7867e470c97a84b7096a07bc047876f009a08325ead0e905aa06645e7c06309352f3618488da9797173421485b325ea0adc19280f108d12f1e72f84188ec71d8c1634bc583da4bd25e0c1491bf11cfe25490670d521cfa5d6c5d120e52e7e2b08d5e9663173428b92f5067a161258dc68f21152c36081808e94c70cfc7a1456b8ad6129c2558a62960301c40b54af78ac2489a576d03b00552a762b286c4950715ec2be808e8ce315ec33883e10ab11d563aa855894f32fac9534a73850a064c1634a6f8a5e29ba538c76b08ad299603f8e848a0f40f422b843b01f10e8e5328507074a0e8c5fe45079b820ea45ff403d807a141c1d183a9166529966008dd3074e370a07cc0f902d929867f690d894bf3fb47f54a3f80e24bca0c1c23b047e02ac13e40fd98a6316a05fc183017e03f213dc19124f90046008827a87ff00441ff44598022116251ec0111c0928de00890ae814b00440524173802205ca01bc011006d018e008806282eb00440ba40a78022029a519c011161928ae0088a6491b7004446d479f80221e7a4edc01113b527e600889f88c23004430843d380220f4a0efc01103bd28160088f9e93d7004465549b780222c024b6c01112d915d60088574931b004478b46438022190a4afc011215924fe0088a3291f7004485548f9802245fa47ac0111e5923be008929e91db00444c6472f80221cba45dc011260922c6008901a915f004489248ab80223d2232ec0110cb9100e00884028cd70044335489380224bc2448c011233d219e008926e908b004493b481180223cc23e1c01121e5185e00886168f4f00447cd47a580223d6a3c3c011194d1e0e0088fe88ef700447af477580223a3a047c011011d1dbe0088e62803f004400f476b8022394a3b1cc5305611d6e24e8443242d1d5674a851c8e9b06844224743802201c483a9165131e1cbc0b6473580e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c35140ab82d600dc28a403f85c62eb40598001004e0d0c07a85ed0bae1c3435480a703da07bc2e6803f06c615c4917860f0a2a089c2d2823307820bdc335893f0c0a10a4225884d134d00fe05985cd175a0b845d680b3000203d42f68141007e0b8c05381ef004e02ac047819b0ac2269c0ad828f1651056e5d680b30002009c07a82e30282029c0f7803f0156023c08185cd02b60ac20cdc3430bae1c54367870b0d621c3435d86030d4a1c1440488ac82b717b41a185d70e1a1aa40ad819b025a269c1bb837505ee181419683291099056e1a185d70e1a1aa409d815b00360e7c1dc82f705560d0c2eb870d0d5210c475a887a81570d0c2f685d70e1a1aa402680ab0ac228bc30186a506e21bac17b8eb481571694055917a828302cc2e68bad05c200fc5d682e3014e02cc0008027068603d42f685d70e1a1aa40f681ef11620c1c0478103033605041e7874d0ac2180c35286eb20ce1aac06c8a3e879f07bc183808f028207b401385cd079e0e0c22392d705da0ee21e7c5a5079e09da183c06d1dd60ef4183839e807f0b8c5d680b30b9a0b8443a8bad0166000401380f50bda0b8c01f80a703da07bc2e688b102ee040c0cd8141079e1e9c3a6c0371eb90f3e7fe91fb0cae167c28a42e381ea029c0f78bad0166000401385cd050a0b8c19983cf0ae2295c28a832d092e0b1a1e7c3430bae1c343548215058e21440a8808f009a0f3c517837105ee1264214844b10f50f3e1e785a485c70a1407a80a7175a02cc00080270b9a23ac17185710a2a195c19680d5058d0b8e1a185ed0bae1c343548215058e0b8c1dc82f711520aae3a682aa915304ec21883b905ee1b6443d44318e1a1aec4548431121a228a218c43115c123ae5d680b3000203d41428027068617b42eb870d0d761aa4163813b11d60aac37587051e822a7c9098b0691d72eb405985cd245e0a1400080270bda029c0f681ef11d6053435285610cae1452475c21510a217b4047804d11ca055c7b3803706e123960bb804a90a315dc19e83ec82ef22c404787a502ed0b8e10a92e9009503d65d680b30002009c20b840d0812029c0f7841b011e040c2e6810d07de0b8c07a88750d47051497640f5a45e05c44d38079868617442eb870b0d621c3435d86a90d4a1a8c14d8eb701ea01e47538ef915811a8e5228c211d6e3044218c53b12250b8e5d680b30812029c0f7841b011e05c4206841707de0004013810d0b9a0a144bc82e302a20b1a171d22f058e04ec44683430d4a1a8c14d85d70e161ac438686a910f603d6833842b1d6a10c4232846701ea3a7417146a38d46308445346a395be2a4c5738aeb02fa2ada32bc339088e0cb2053c5cd0d46029c16789a7173e145a319c2cf0cad029e00080b30b9a029c0c08125855e049415b40a7975a029c319859f189518ce0598001004e0d0c2eb870b0d621a8c2e68603179616d2053c0b3175a000401383430bae1c2c35885cd16721a8c05385a50af2180c5e586291a5a18ca0c0c181222d1aae4ad894f0d560c9a3d3c561134e1a9614d83268d472eb42f680a70b9a2ce410a86a3059e1a9472e85170ac21d6e6af888c8d4b02cc0008bad17f603ec02682cf004e0d0c352851906e2158417b85d71abe1c3415586a90e9b3ad4375c9110a762b2a352c0b300022eb45fd80fb009a0b4c1688285004e1bac35283390a1a0ef42238e8d0f0e331a352c0b306722eb42e68b3900022fec07d804d05a60b3c14280270d4a15841a1850d088e3a8c5b185d71abe1c341558911120a24d435492128dd72eb42e68b3901662fec16985a50d4b1e94622886c8d47173414280b30002009c0538d79056e0494091811f01fe0dd428b83390a1a111c8a3868d92be21b2053cbad01662fec20d80a7059e03ec8a7856111c9195e4d3829b0505029e0598bad08362fec00085cd014e146488b8579161a0ada053c0b3175a173459c8369014e0a141438c4b13421684319d1fb03c211a65b188be879321348b640a781662eb42e6841b00022fec15b8103011e15e428b403f92b625544a3894f129a435c4a44027867e041497a81ed014d000605985cd175a0b840008c2b016617345d683c908d200fc151828f053e3284262807d031a064c67180c1004e48340c0c3390cd5009e6df8ca10302009c28a85a110a1009e6838ca106d20d945c78d6f004e371201fcc2b0ba211a400087bb0b9a00fa302c325065a10a43024469879202cc19f84690b660a8c596446981660cfc1e480011856173428a84690b9a174415d82b118ea10f41c1446988da0e0a1e7c2c50f4a1a321e4c001185617443a687bb098a065c94041a38b9a068c15b4001816617345d6800105c315dc128c33d0a2900060008bad11d60d0c2e880b30b9a0aec2eb870b0d620b842b88b3904a20a1414f913485c323ac1a185d10bae1c2c35882bb1bc600046ed83c9016613f42348251050a2684151829f1aee32846df805d049a060489a8a2f06ea37347b8866b18060b84791425183da17341e78a2f06ea0db47b88f0b0e0e0c840b9832f180602bc65483a11942341c1288c4c879f17345d685b50852376c6f1834d0b1614542d28325079e0a943d38ca11a0e18cc351862f0dd6313430dd14501d511a62e888eb057600046ed8de3175a02cc1a685cd09fa162c6ab85170d1e15e458d82851342) (ReplayFast.packedGroup 6 0x30341b283670b4a08dc14d897c879f0bdc1e789e10bfa27c21e7cee5064e1c34819884c832f065c1bb425fa54e0852008c0110ba2097c00043ab815a16921b8c1f101ee2994097432f971e313408a8d06860f0aec0da8d07110a14bc40542e3826a29a409940bf856602fc15842a39c5a0b9c776425f802e21dc2a2852d10c503a620a8405011d02fe1738e02802300042e682e3048a0b8c2e88001002e13cc27a825f00221734821831b20323acc02a82e901d2146c60690830ac20a3c15188131b9a37545c78c4d19420c9c1ac80be8023173412285cd239e0c6c80c82e90a3603dc8418e8900220a3c09a425f85c6174400084f309ea173400b8319061e493433581ed01ee05cc25e9083065e0c1c0da825f1a4a202c2a2880e860f173417185d1000213cc27a830f249a03dc0f6801f228a005c66383070687020404581b6860f000427984f5061e1734171924d03da007c33580f7210603548a28173065e04d414982c7068a1e9c60642e38ba20004279830705c61a2c21a893e860f13cc27a830f0cd60c1c196c5cd2106317c8138c1523490c1e279830f0cd622ac18c8017020a0c1c8418c5f02ea33348e580690af20cb4098805300fa4814249432d831648148904307820a1734809896d056d0916345824524990b8e2e6831b20321de42e583410a2211d20d1d03d179a413a0c0c2eb11b503c621584a90c8a417c0b280d901e2456a0a0c3090cb904de03184a080032eb42f6800103460d0c142818102820c1c09b8ee503421c5438b86390d9e19ec81f82e30a5e2c1445a833325a60b3c06c82df040a0462171c001028204dc0d183070342060477287150d9e40fc1a1891f10c20ccc16785ff05064a441714141800206040d183430ba2148429d892910420684772870b0e2a396c367903f124222e419982cf05064a440a041a386860a140008181034604dc1b8852f07560cb457785ff1cb20b3c199892b16090cb61a18001034604dc0c082850b9e04141968283059e421c94c43ab8002068c1b8852f11690dc646b81a38002068a1a1c0010346239c2978a50865b128c2538c8f123e14bc58241a38a4214ec46c41818302068a09bc137124d0c1e40f852f10a90b8e48b852f15dd0aae6a58afe828324a40c08f2b0281068e49a852f16390606290853b127505062e885210c2904de2978b0e8167188434f862114de23ca055c4610ab9014603e83aa807f10dc2da4001800202cc5d685d1007e014409b81990156050209bc051016600040c085d1175a00fc0a08137055607b451782a50526068c1b6818b0612236c09942aba5ea02cc000818100a20ce40d1818b05560d9c52688db05c3114c31442ab8002060402881a305a6066a0d1c137175a02cc0c0800100a205042bb85ed0ae215e42e682d5050a239468485b51cae068c3b5425182620a5409c41a383460b2a09bcbad016600042e8803f030201440a085710af215dc206841b07a638bc1cd8fad04a207b45178293026e04cc3b58e7905ea236a128d2f5175a02cc000818100a205042bb841b01f60d940cdd1ab10e905c60f7851680a302cc00081810ba22eb401f81710b3a0144081819b06da4bd4184824583da029a028cbad016600042e8803f030205c42ce85770bda15c42bc808f009a0dd419c8a2f033624fc053866b1d26091402892db10e9091616288e50347086c436419b867228bc3358fd08283453c2e681410a29060600081710302066c0f6829f0ed60e0a0cdd2f5175a173405980010ba200fc0b885770af2060415d8339145e066c2498fad0cd60aca0cdc2851f11065e7b883c0830300040c081ed0ed62eb405980010ba200fc0b88197030228bc1b68309127d065e5d6859d02e106062e880b3057617340c082ae82e3173428a914f016600040a0c1ed0672029e3b5893e807f298c21a82bb222200fc2bc85ed08e100fe21a9111067e2cb46128b34800300fc5d680b30002009c0538199028202ae2bb80aa82832eb4059803f014e00040cc80270b9a094405540a7807e128c5d680b30002009c27e80a70ac215dc0558a730bda0d0c2eb8603064e0504386870b0e2a1bac38286a90d621b3c267842b20ce3ad423382450999029e05985cd04a2029a0adc8fb10e9029e2e680b30002029c0f6803f175a009c055818d0326056c01f8a7310e9056e0b480df258a007a053c03f014e06645d680b317f6000401380aa814f2eb40598bfb007e128c0008027014e1584055819714e63f4488b832502830c9c30186490dd502ae2f684c4814f2fec62585ed03450036006837080f3102420d808e807f02ac01f8875175a15c47f3886c807f2eb40598079015621d410a8851175a000403c80ab014e00fc14985cd233222341678d5f0ac213a42d240ab814e00fc14f81ed03de2eb40598001004e173405586710ae21454458832d1cca136432b40ab80f200fc05381ef175a02cc055808b10a2085416a40ab80f22eb40598001004e17b4053803f052607b40f785cd015643a45e7863280f300045d680b30bda029c01f81ed03de009c2e6840d0812106c07d808f02e201e45ea922e80f3269c1f7810d17aa01e207ad0350e4502ae8cc88e4807f0b8c43a80b30b9a2eb41708001007e05040538bad016603d40f681ef004e1734458808f009a02ac5178374815716947ac80aa8283)) (q (ReplayFast.packedGroup 6 0x11c61b480f70a3110261ba837706720c8209fc40923d204fa0a8c15108e212742d988c688e3054424f44678f4a08c48ff4451803623bc4228217029a023a218c2150939109e57184a715d110663838320880f497c80784a317d50c1e18380e720790eae025887086e308dc1d540ad815a115219ec96f171a0d646e5432d886a033c46d9016860f054c21b8737093e12c453c42b19e7627ea062c0c517d1091e86a824685472b9477d81db088e3a5a122c8b102dd06a628d82e92499049609280f282ff4aec00f41338622029a006c0ff01be2f02002c28524ad00060028001001a04cc922817e826700140068133000217349228244832b1dac29c4133800245c421a817f014b1154013c311127d003600280a524f2001405280010a8a150401384f305ee26e44ee8a27026613d4279830b0cd647042e6833f001a303428d840704ce0a8c2c241338db227b2052c005060e174405282bb0b9a0dc4000842709e60c2c3358005014a06540b987c308c2000427981a9061619ac17b85cd004e001449f8415228a1a3c06881ef0562062c3b7898306ea208c40c881d02660c942dc84ab1d8d06a6000830b05ee19ac2e68005127e10548a280d105622d1c1678823103220740998f3b09561c7c353419589e60c2c33591c10b9a0b9c19682af05660a8c0ca40a5884e0004279830b06e219ac2e68461004e029445f804913f205cc20c81a9127e0cf4606851b06ea099c47644198b9a11847778cc6867b12dc5e385cd067a0d943a4808f03de145c20c84df0246190c15b40a5804e0004279830b0cd60014052843113f10296279830b0cd647042e681db05ce01a4052832d0a360abc4b483650a1a06c41cb849109bd109e002927a882b173419f817503da146a1e4c0cb01d50cb62e681ed00d22cc413482ae860f236429388dc84b3007412c4271862e13ea12cc01b000d091e12c81f083cb01fc046842282ff05fc2e88c0b11ee14bc53b417f8a8a14fc29689368267212c2a0881a801b173419f851b03da003462f87c2801b003427b40bf83de1612052c5cd05ce01a41f4851a804f4784002c5ed0009004686a8bba800f1f0c279400582660dc405280270ba200042c5800705760c1c0248e1d096615e485b8f4d1aae365460181fb048e025c2138271000a07943374007804e04cc1b880a50ba2000400891c113d602fc15d832d009627e4024801b017a1df40a388bb04be12f41658ce304c20b4c6ea8de31e9a05fc03c8c03000e376a196c30713f2006c3be832c817f17440008011004e04cc4f585cf057602fc08389f9060d04ce1b880a5004e000400891c1026613cc1e48e1d12d2076c7a58eb10ab6052c1e7c5730c250f2618389f9096642dc7a6821924da01e42d2857302ed04ce0998371014a009c0008011238227ac18389f900361df406f832d028e0b2c7a6816c865b269c2e185d70e16396c015829b239a267a099c371014a000400891c113d6173c08282a30266009c183d12f117d0a8e2e78c5f13f216d44b48f4b16f60f942ad413393f2006c3be844101be1e6a052c0a5004e174418340a58022000492280010022009c4f582a308120dc405285c30266175c386870b0d52396c28882f7061621b44fc80ff065a11c4643852101b239041e785a50ac20f244f043cf84622cdc16280d50f3d0cb62e185fd113214bc4714133804e000400882a306e202942e1808b010206dc27982f710da27e407f832d02650296045808d13d6173c082833b1eae431c8e180a5088210f494c834923964812151c0010022470401389eb10da27e407f851105ee0a8c62f837108a214ec20a8e412152119c21485af01aa0f3c15b8b370ac213a2233c0ff0036035c3cf814d0b960b143d28f610b491056288800106e2009c008886d13f2317c2e185d70e2a1b3c17b84a10bfa10542338a4312ce12a42b084cd0ab60fbc85b85a48bfb175c38686a91d6a265a2e5c41b06d6092466344a1800200448e0802710da0dc422889eb13f2144462f85c30bae1c2c72d82f701fe148406c85cb0f3237e415b84a1059e10542338f2b13c1172e00d839905ee172c0a784c51f75172e2e1887b0943175c38686a91e762252228c4a1218d0dc627a800084b3096411d432d8bae1c3435480d908a10a8e28882f70022000443689f901fe01248e0802713d60a8c05f85c309ea16bc196852101b2035c09983711c8205346a482ad010e1e9411e432d85ee0004024832d0a77036429d457983e21404881453b8b861482196c13306e2299419645218bae1c34354845188a221ea288c4f3000113a683e80fa8943128403f807489434354869823c88e33cec2288eb501b239044f14467958a14bc4844415957614bc483432d826644841564027804e000400884f30b9a13d423089eb0ba20aec841832d163607b48138173228a034425e89830cfa378a013c0110002009c0b884f30b9a13d42308253082a22c423889f9000200444f58467210511c606f8cc682e317342bc817088cf004400084f30616094c27a92452382076c5728f4b05ce01a422383630af20e64025846712b616e4772870b0d622f2c4b044678f7643a424e446186ce03dc28d443181fe173415980f71dde04d220ac0010022094c27991c113d61734436804902e6184c9228027097a043427a830b069a24fc21483cf0ac2) (ReplayFast.packedGroup 6 0x167c7f3450f80e202442874ad3843a1bc2568c21921e901b61de85590abe01b451e4acb8716007a1e0c07100f61bc4287907502d6086410e919b018e09f41de912707812b2697784d8815702341c380ab14f30e1c1ef83b8948f3a7c0ae42638672098a2c0c38d22d234d40a581510b0103e655480f9046a157c2ad83e52275285e0eb82cf0bee13b21ffc14b07fe4002332c665117509be43a888d10da222410f88e50ee234cc167826e8ee30c1c436426f90ce3f920c9c38d087a09bc7b6900d03261dc41de806f011e15d450b47718b3a285c0744665844a23ba2e9c3790ee10c1e2b08fe686073cd452390f885cb0e3434a41a38516199206dc0db09ea220a06dc879000221d41428c7d110e2b2443e85bd1596036c43b81a305ca22020d1c00101b621ec43a85ed111231f444384e3050a22342b28acf10fe0c1c0d18a7885cb30a42e98303111a1c2c72d870d0c3e12a44958f2b1fb60b9416790791fa92b3e2558b6c81b716f406d4acb90ea21b417e911d2146221a564c87510da00048518887111a16e461482f706023ebc43d41a3886e18a40d14ac5890211f2560d09723e24a0a55dd04f13e52ae64f0863f139d05e622b84551962039a067c439019d03c62e080f08147028c0bc45998b821662032c30900c92ade88a915916452aa634a8c87072d2a7e46384c4868f15941a34a9d860213c252cc39304290c461888a7f14b204ca549c2851f652a1691e8942950310dc013904e94ff10dc49f42f1915e0bc2528ca51048d29ee15d8de494f33ccc386870b110e21d49598884879f157c1e7855a94ef1fcc4464a75811a3bd2539c1ed056d28ae1888a2a94df0c4422a4a6da28a03b251cc49f1472126a535c28717dd07ae0f5884a94d30c2c45d4a67844a1972158c2b113b91b9638985fb0e1a1a64372450d86f604ec2864a638162090252fc3f5252a26c252dc9bd07ea273a301c21f0c05296610e8c790abe15ec1cb46e58dca2d54523c379148d294686a81eb0305293623e8558948f15842ac45898b121e942d24a45a1aa4aa2521c1fd1aa128d603e92c6946301ac8ed48a7843a180a0eac5b503aa1daa452c1e52335228e45388a3085e2292453c42d0856229a1e2c3c522e9141670483be85f70bec28249c9985a2cfa4bec30120c524666938bb9198a308c089891892f315d42ad4975a1d20d2424d496f803e0e542af45958b2a0fbc3cc46eb8dd60ee2456c4871c9e10b455c4871881a124201eca7f14b60dec533403390e200f40888032901f22b44078b4292db2e6c687811518a925ae8f583be92c3052c2218395093d25560c58ab4927710fc794493795ae2b442b68adc920b2414567919485eb16bc17a492980fe02042c3492181ee0cf2482cadb15a62b62213c42712090956712836122ae2ea2080c10104aa383c1aa8e0692272e6c6fe83571bed098e177833504c50bee48982fb159124761fd900885f70bec17f8aa892270bf417f8a8e92233cfc5834907897a241a484cdff0935241e2088de2884f109c58484a515f124162138b148823104458b896b094a2bf247bcdb51ad207cc6a148ed88de0aca269c3fb09a523ae78c854a91cb0e2c2af48e38afe1e9c6f6453998e614e45dc454d9c7215346c54813902624f245cc485175d22d669183571a2d22b64e48115022630c2454c54b1eee208a005cdb919ee362c700800b184522663df909f003d2256309826290e32d645b38c5690c734445d28113195d214603684249047208c428835b06ba2ee2428cbb106be38fa407ca5916951e9e40787a6909b12f442643a99bbe37241d48c06909b339c6f1484b9cfe156a41ecd271772044c66248239c2e383c1b08ba08027208c0fc80129047310c0888c928a9b153472548218002379240ec23124c9203e53d880e90370fec40548199c9a36342a68e3a867b0cf440c459186321072296c52d1c9636e42c88e3e90332e4c6ef83571b9d204e481837b12451fa63f48dc4901f4644542480ba59a166a404c0b708451fa65c783531b9918ee70182b28233135431d81188f4f29d454046db8a3e138436d479b80c641423ccc6d70c3e445495a91928d3f10dc34f82eb093d1df6142883d0cd51de60a4801e865716f4195476f8a1e43d48b292e903960bac45788bb25de47723a6c40b23611d262168ecf1e76144606c85108e6b47cc4c7463989c630a431c90e082ef01e40bb424f93f2005a0e0cfdd23263f5412781c08e3f27e431046ab81ca1aac46d47178ed6479a382c56517a51bae53e836e8d570a2c10d86a5859647fc76e46a38bae3f6234fc43714da1cda341c3010d1119ce0ec84f88ce3005c20691b08cdf01c40e3407b8a1e01ec378466780862e3a32bc23f23be0902324c3f7139d19168b288af25d118e60eb82f70bad18ce6398bb9022a349a310d2fd10d90f1e2d8891c816702cc1e346158b8225d2285c5bf0a150f2622983c8810f0644043460f816e1fa2302c01b0ef9090e02d82428c07199c2ad450b8a6e142a2fec5c70ce5175e37891d3131d16a678885a90db9172e7078da30b2238622bccf33153a1c4a29dc5b50e0e114c18d453982223312296c6831915148630b82c48a230bdc39a450da452155227bc04b133913a62b28508896f20047ee87fa896310f4257911089430f7c2c2449186260f02155cc110555))) (q (q (ReplayFast.packedGroup 6 0x12f2301c3790ac21564015450785ca087c7f3869511ca23bc4338f73202247fc72b893e8837387410f84f90c0608a485143998b9a04cc54943838b9a498c3f684f3249a20148644331800241ba18dc001257109de1989196829f053c2d792aa837f10dc5269196831316cc2d78a72829f10e421d84370b6616bc2f58b0b036a11742f4850702da050c0dc866900fe053c0c4839714ce157a0c4c5af087210d482a924f10a1053e2c2804b0cda409c1204125887216bc21a9245249a10ec2d9845d204e13d206ec6250429002e00591d101ba0e741cb84f309ea023404083e5079e45042d240dda3a2002c06e85a507ca0e6427a8571165a053c00580dd0b4a13cc8e883e5073215c42f48bf50bda049445588ef073206fc15d8e92824b47444558a7d0cd623bc1cc81250e6e0c5c028874100a60622092c8ef063606fc2d78124837f126c02892f710ea05ac25980768313152c447414f801603742d291d10bda18945fa88ef029e4bbc43a414f89ea05544a140dd89ea03742f6862523a2053c977814b216e05549118189073105560ec801e829f47440a7895f10e9053e27a80dd029e06fc5728154829f053c06e85ed0c4a486410a9105140a06262cf855a82cf172415d414f81ba125c2f6862523a2053c800868c82b722d45b0414f89ea42dc8e8859f0ab60e640a781d92445053e06e84971021037627a859f23a213cc42290b701ba156c046808107c61a7c24d9105088a27e413b40dd8732156c42290b6801717b400484f309ea0f64309838301ba106c0ad8167001622bc2d7849b083613d40a78a54801700241ec84f30c26037427a83830836056c0b385c90b5e0bac455924506d60fbc00c81c9039607642ad89790ac216844bb80ed0312002c0c38131168220a40008d9e801700241c180dd09e613d41ec86130836056c0b385c90b5e072c4bc897722ce13d40e5855b0b42002c000889a8313172414e8ed70ca9059e27a89eb083649142f485b502e6111424b81c9039607643fc855b12f21684081818901d6059c005800110e51956434886b10be1bf442e415b80ee01d40ec8ac881bb00245b9800909e613d41ec8613208610dc1c1873701a6172400b82eb2396056a014c69316762cac01480dd0ca92dce2ce855a81a716d474b80d3115d002600484f2870713cc1ec861305d60e0c2f688ab1249295603c857512f2440c7a5438387b213cc3098495031a16741c1493d94aa24f410281fd1a9924f65bf81fb16e50e0e04484f309ea0bac2ad8845216a08d40b5887484cf099c6a9828f070524460d0894e83ff11ec23b843d1d41038e00080658b9a019448885d90e1a1b5c07182f708b9038e88a802a80cb039407189110ba224f4229920f0576019431488af03fd0abe19e899083ff07fc4d082ae83ff3104015406581ca1744273893d08a60aec90786290b3e07740328d3f1b322e4c0ff88ca80cb03940328054927b174422a8439086a039415d893d03da1972115c04b04552bd696b8efe9223295c910857100d2029a155c91105562bd2327c8231f6225c226bc64f234101b61c68d3502a2135c0364baf860214dc37d4a7994f21562313c4a90856189a239c5431e8907ae23684731d2d02ae386870b0d76396c1814011a1aa07ac0084073871a01cc2c0898f01550afe15f908492230aac4884587961624a48b08586975302245d4482784da209a5d4c07d04f92df65be8d7f06a635f25d2c08d1ea92e561b083551729248e0b7892302d92e6e33480891d012e6629c801316ee2e360fd8b8296f738241cb4a639ee2298c02b4b6d961646da5b3cc3916ba04446444b37966e3cf25acc16f161305b40c38ab493130f7c2c3400f9b3635746f68dd1001e378249ec5af161124e67fc8f3d047923164c488c4914f24e449e84e5114d2d5e33988f496ab086c53549db8616276c3e14a3f803601c45a28a3e9607435470182c494df012400f49db820e23c44ed81f09283129c76d8ece9237246c81f4923830e19a248dced91d9d23c62e788f0832b06543b58a6e920738ac6b6888d16062212453c91b1282240c4918acf127909c614488a683bf09c421a902315ca3a5c0ef4b4b81d20ef24b9c5bf02c9095612a8972968710dc91f47318e622d5a59ac4a916692cfe8d184f2966b1334598d061234118762b3861c965b07240084b29834220e2593c30f0cd52c8e12b884a963b25042928b268ba7052c16585d31ed91bae78786ea9637432c7a04b17885a2c7a58ac5cd06c639bc59c4afda2ca4ba417b8379230528ce1899165131e0fbc57e47538df63e743a94731886a18a45194181886e413c81e8ed10c5248ac0c08730961f16cc143828908ae0504073496b92d61072478c28911e12c36704839c961316cc58d4b0785fe26fa331c663097d0e2e1c5898e960b10dc7d34851819e197207ac0f50a1102ae88380ab10a23af257ec37924b115a674a8569077d193e32784be95bb2acc1808adc88a303ec2284af9886e2422577ccad106e37ac4174aeb9506156a574d06d0055190e2ad855f07ca190a573c5cd067e146c0f68140941f087456448a78882283a21fc43f003d0f4610d871c81f303948d583d11da20c2421d876b01f2229a157d1631ffa0aba571c55b0abe15ec89d45958aca16520a0c14111e92b867798bdf20a92b7e06f92a095b7) (ReplayFast.packedGroup 6 0x8b61bc8495045a0d44015436b944e0acc4fd82b509ea357c141856109463fac1b58ae906a30e541a8855a86d70acc4fd8a8105690d460e5801f2432268a15aca11144e000415989fb086e0ad42708a19066f173401f828513450ad68028e6a8567289c77289a3050a446c49589ec84b715842ad41ff9fce00c20fec4131dd507ae31c895683cb031c0b180e683bf17a442041cd86a220d208ac8411cc204161678a4b105502c600085d114f5028e81d882b0b022032023c26d102d00c64ab8031006b09b445f403184f241cc6dc4007808e00c40038d57023e17cc0008a1b0a06013427a81fd171600d40584047800e23c427a803104b20554000811f119100d62e781cd11da3a5a018c0a3000e355c026834d172600d40238c07006235ea051c04d000e13d447885cf13f23bec0ed866b1d2e0acc23783750e220dca023c0070be613d40e580b0806b001c47884f5009a3b5c01a881d140a42da01ac1e502120414003804d1dae2e4c2f984f51aae00d447885cf069a35ec02e824b03fe162c4f589f9056a077c12d8be701d601e479b8d0b18a2377c60390b1022a028c0238de9075207ac4ed41ff800e23c44fc8007009a09e476b41e5800e173c4f582b280631c6c018400789ea072462f80068163276c27940778b3e3d8411d404d89ea01340f284f3000e072c00e91c100ee03dc2f980b1130e22ac1e740b1809a07942798367000e073400e807701ee3c2c2f688ab0cee470a03bc04d03ca03dc4fc800709e607341b585a501623aac7d59298809b13cc185831503fe079408f87c302aa01341b381cd00ee03dc94c91c3059e128c141895a80ef01dc1ea833702de21ca1eac12d0c210cde095861085cf0fa41ef836c83ff13cc08f8f0b03ca0aec18b80eb0f86072c0de8367010242cc7558f7101ee17cc49486a10076286c0008d0b18a2301c6208d7b18de36620f2c4f306ce00645ed411f8b8e0cdc08f81070f51047e19b811f05ce13d407b87c306e5047e92287f5023e048c27989f903760c5435e87d8824704ac075411f866e171c92287f50bd217ac1b98375062a07fc23b812303ca047c075412382464b220f2c3370bd217ac2e381e503ff0dcc18a837507ba108c0ff87c308da3a5c27a41e5866e0dd42f985e90bd60dcc18a81e51312467423b84f513f216cc21e90471ce605bc2ac91bb1d5e0cdc1ba8373062a411c0b7886e866f171c19b83d507c2323c82d843d09ea03340aa923e884b2ddc5c68bb887c30f5419f833b0b8e17a42f583e1084a11e4220871e884b11bc2e38df50fe90f8627991c111290f562e3833708d60e2e33585b484bb01fc12e8852860b0b048b1409390ce0b2a023c04701263e920d7c3e90b49026604c83d4835b138c038910b07de1d4a0d3c14b079905262c0804a8193145c28d83e90c0d0236507823a810b459417b873c81074864114822509b1015e2e484f323822c9c2da817305ce1982007c4f5001e41d458080c724c60552007c057001e02148a2885d010617242f74085810a0554569801e810b0c3c1c540578106003c42e8e1d00ae28fc21240578106217402b85ee8107003c03884dd096643fc10c878280af01c40b6885d10be03547fd400f80e2003c0d2805722ca0ef4187808302da02140ec8155028e05243bc91dd011a43d442e8e80810b021403d4083801e015c8b2830f01be29ba02bd26314de003c931805700e2037c0b680cd0292307c18a85e901060b8a02bd2630ce2020c02b8e7909e5020e00781ad00e204a40b6807b02aa05240a38c1f062a46dc62c808d060a43d202bd263001e01c453780df02da033409a400f8192003c00e801b09ba1912007c0c909ba01c41de80c9034e0f841f183e5070a1d340d78057099221740418019174a43d43b791dd0bd60af40d982bb127e2c0c2a587a7001d020e03883bd0192069c1c291650632055474c80eb0de2020c0b641a7835e069c34284db25de05640aa912c884b2c2c212801b061e0bcc94d81b901121a443a140c990ba17bc42e8b0b084a498c0644425a5d202dc21240c990ba217c58580c9073d217e0aa807a81932c2c0388149088a4bbc0b692f701923ca242ec5e90ce11de65238b450ef11096974898f062a1092283ce1d0a0d20a612b90708f971f2c1e784f2903f085c11e4805912219122d5c89125d116360a9896e8aaf491400b44d390c224c4493891709a61b1c72d882889a724c44938917095217042698deb126624042ab84e90a1224bc2b0855906f20e3448f842f1f0a16348d445579266245c392870f1cb1134e4988927122e12a42698deb1201134e4938917126a12a440288f30b56242c2f4893107f620a439486cf0aae134c40f819d21b920a6274850910be24ba2d5c80511e624d441485ab125e1ca4274886a900b21744858829100a21ae2f48930905324d425488290d4e396c284885f8ac23f9c473485da0a628cc48f482980e210ac8338eb501b20bdc83a9107131e067448f8379181d201649a84a900e224bc31584e912161c8c394842b0d521b3c7f747418b821594921448b8762122c7ba8cb1224d1bf647588228d27359c6d881f9176114462168e590e1a1aa435d90670a223ad2346c4a9229519b61ee8be28cd320e442186ef107d195641d81a11405056e0ad865506b20d545ae46559a260d845ad46138902)) (q (ReplayFast.packedGroup 6 0x3e447e5882d10720fec18e4047805e077c41f804707de17ac41b83fb07ee20b44178313032d011e4218833005e077c41f8047107249142f58277106e2cd441d4047902e00bc0ef883f1086011c41d850b0dde3294051c2f7209d011e0ef883f102e14dc42188330b8200bc2e285eb195a3aec2b091510056145c8cb85590ab60bbc0e780a6805f011c017882f108604144154047822a20b40518817008e210c0e6883703be20fc415826d101a0a9c40d40478bd6011a08ac115008d028e02381df107e028c41681159086047c1bf40a38a86205a023c1df107e21040238541102d011e41288431082077c41f802f102e011c015826d2571011e42081df107e210c0238114805f07fc017837f108500be0ff8831054a20e4051882d06d6077c41f8843005e1a1c2b08565094e00ac8b488348147077c41f82a5107207fc42188170a6e0ea42f5883704da028c41a84a70a16202c41d83ef0be62f2410643a99086077c41f802b104a06b4406437f8bd607321acc5e9002d07360ef81cc864b46f436c41cd839a20e441f82a506fd073641f8cad106220dc343882d107e0dfc41888330b8232b441b83a906b2210440b850b107607343598723170a14241928561232d073629b86bb079e00ac1ea856122d207342ac43d5916614221e7c5370aca13a441286c50e4d0ea68e0883886ff20c4419882f15de1b2435492131d6a46f441c42a78946129c850883484ef17ac1538833106e0dfc417882d07e6210c34685610aca09dc015437f905a20cc3f684f310620bdc2f588370bd220fc48e8842863b0c741b5c5eb106d0c761bf8835094e3a6c41d880d15ce17ac41684e70b8e162c7d7836b083a197c18e82e900aa0cf21bfd03d0b8e139c2c5837f228a039c1b58a6110550dfe21a904f05ee19a441d8b0f21050dae27384350b16033c22a82f70cd220ec8bc886710550d662e881ff81622102082c10503be20fa082c817107214dc13681050056159495c859710821bdc37a85eb0dae396c41b9115209a13a41ac4105902e20e429b826d0b1604145b78597106e15842f581fe820b1bdc37c86f50dae1c3c72d8f33108217ac41b8825043e04142fb8f2b240e13ac1acc8330ca220c21a8c1e101b5077e05881de854f17a441f4047808e20b41538842864f3be401542a78ac2159c41d9211248a13cc4198f051061011e92d87130bf620bc1fa853f008e166a152c80d001e2092151c2a309e9092621b9018829326444ca8993254a265a037cefb1e9633a2011c5ed00460524436402384920c9c011806f00e217a43be82c5059e128c152800111150a9653b888a82a30a9c5e1406f84920c9c011815100de085c1198a3d01d21692124c3850046125412487a5033244c2124c2490712008c24a82a51d62007a152c23b0436007a124c02307120e1400c88fb0bda22ac3dd402385ca085490c8e5d02a2127424c8feb0b66110c2f6832700de257c00f824906a2167c3d285a3046e31c41f683b9052644f41528367069a0dfc7138ca11a0e31340118b8e86a3397424c844312be0b3c2f483510b4a15843ad888a86a31264221832712be01bc20280fa864f05441de92f9103e03a2187c14b0aca425c8c9820b06f20ad630682ca835b15940d6422d8952211a0f5ca831fcd025e4898b951be60d645cb4095812a025c68240f5934601ce03981eb01ea00ac4ab8695190e141c95f40f580e627ec0f58957144e0a140008f33125627b43858e5b0e1a187c92b8a190f7e427c53740739112268c0398a07000208b44ee81eb09ea052c8a48eb1179e27b42518a270fce1fcc06c82cf205a3d341644073800208b44ee81eb0bb21c34354807322a627b2039ca271346222494880f50002176438a86cf0e16396c015807313961f6c19392411432158490889b881eb07ac03984f51346255c041c69503b242a41ca801e80e708b40418a07056a07ac8b4856113ba289c8e0807305ee0c3c07a88ab13d9020e15a903b13da39643858e5b22d2158451389a322da128c04142b583d6268c44482b1801e0a14761833283d708b44ee8a11056227b42de8e590e1a1b5c354861f2426272c0008889056a07ac01542b5856a281c444835114220ac44f6822d13ba396438686a92426272c03689a2856b22241a88a11056227b411689dd1cb21c3435492131396000426482b50b02268a1a8ca11056227b411689dd1cb21c343549213139627ec4ab851111110ac65088337140e2eb41b589b906a228647648a11066e281c5d6836b137208b44ee83511432138438686d7240e272c513840b0d761aa438585bb075227ec158842d05ee16b414083cf07720de47e9813b134640444ab43cf845a27745088337140e2eb41b589b906a2286427086d7240e272c513840b00562ba43cc43a99f7e40ec1bc844f00550dae11689dd05fe176438686d70d52455477b82b115da272a1a8cbad066e281c508822d13ba174419f80310c7e17644e5870d0d521aec5eb89fb0e92222219bc4c923c10ad611689dd14221764386861f0dae18fc4e5802b09c6438488a81d705ee22242eb8956856700ac0008c28845b0acc4fd8001144e0dac1678337045a1cdc251872b15d2268c31a8888845b289c772870b1cb61c3430f82b509ea0acc4fd8a19045a158419384a3134636ac444422d845a15647f58d630055) (q (ReplayFast.packedGroup 6 0x39947fd43af8c4a17a40b180710baa160c2d4858300be01640a59081073a30bc22d85fd096a1a5c7ef83af13ba0c043fd44b58d721b0c25a84dd0fa917564cd814b0b7717241428b0c8b5b160c2d4c7950f2612bc3c4458380be1ecc3da87b11f421eb40a5878a8afb1e843d587970f4612bc4dc457b96a623322a8c67f16fa339c6c4445b88b640c421c839c8a9f48241d9853985d60db226ecfdd0fc112d602d805f1fa639443db44af80be016402e9025075906ee26e81bb0a7111d60d0903e884310ec21b84390176007a1e3c3c7044a05021e3c2cb051605021d2c3790d290cf605d81dc817302e44b5432d93922d9a157cf7f04750a267a7824082f3079411e41099c72308c1d28e3e8177007405840b383ba02c610e81068143007c4338f7c8137026c0508b8680ef005c0734045a2363ebc1438289065a007c1748f43061a02ec2e78435008a405c613847b03ca0a4434f8e90808b02c41438289065a007c5158f8302f20c241748f430cfe0c3445782850176173c15d8109008a02cc1238a1b1bb22cbc01d88131f8a01da022c0450cb21452058c2870512007c1748f430161042620e810882f30a1c144832d003e0c241748f430cfe0c3451580bb0b9e10d423a81790cbe12d42f6806b0bd61084084c33d055e0422196c2870512007c05d828514563e0c32b42afa22e3d7489183c682131d4447140bba2360a2414380bb115e3eba05dd11b050e0a2480b832d050a173c21a85590abe086400f855114560ba418492bd0cbe440423d80e707d6042451e806b095e153c05d8a63055d02ee2ac855f147a08c405d44af895e224a05dc3eb050a153c7b78fbd00aa02ea2a8c55122360a1c144801f25861cc22a8d11b0512405c21a86908a9f167420e432d9596007c19690b9061a263a083c55b149e157a053c107051200642e780a71679152e59381748a830f440254415861619ac20a443f86761ea421f847a8a7f14fc292852b10ad14fe42a853710b114be0778f710e06071a293c43d1cad148602a851b8a96468c4114511803223e2285cea301d5134e26989348a0714cc50d401380262e0a274cd391a9e07dc47b44dd82de3dc440744db919a09b44dc44d989b2136c67f82011a01136e0fb81f31a09136667d8cf903f633f225fc55b109624a441442b582960ad224ac02b00024382236d2631f0511662798c5f0b9e05d400f85b31139113e00085d4888309b45b7442f84da0c6a20dc38d0ec640321f0cd6f005d046e254811a807310bc2558e9b23421c8c36b86bb007212fa158c3e10561104e18b8b56880b0f8c52c417b82f6351a1f0c06d0b010f5607a8a24857f064415f43a98af639c2198c5c10e7d0c4618c8310863b0d34454427f851e291212ec67308b104160248285113103e614280831f85021646a8105140203e40158327140e021429b831c820b03e40428327140e00ac5058881129e2354136831b1412041408f89f90c0a09fa082c10514060c9c50380f9005623541368a0b063628242e28565010a27144d88a5f083a150c6da8e4517522e9412e858484ff03e40158085138a27cc1bd8a0b064e281c4f2829b04fe3be207cc881133602144e280f913aa0cc45008301129e0c9c5038fe70d2a15841bc88d50a6e09b42cb873d0dee075c34c90cf16d50cc61d4894e81f3253c07c83a9140103e64a78327140e02144e280f91362297c29a82fd07aa0cc469d81d716d6266a1eac94f00d6266c1e7cc8701f6292a07cc0f9037f0c9c2f740f9929e021407c810514060c9c50385c51416235429b826d079e2b9c58785b5007e06fc14d856100cd021604288d486ff1aa435d8748810b02141938a070a8614dc4d891c1140102165058327140e253c042802b1102003c0d68a0086630c9c4278a06810b041450183d50ac215f41938a07129e22044cd800f00e20f0410f8a0111aa08f40eb826d23360212193c94f020a280c1938f8f13350c9e0158327136217a45048001066227542d48881002e2802198c5e9066228042ab8880866317a450481051406038c440432780560c9c50084e3129e04145018a0b0bd228242dc80011e660cc4159870d03ae0bdc36b861f06fe27142eb888086ff0e8490380db01c62752193c1051406253c4fc832713ca041c2208f62864f49144ea84f305ee282c36c837e820b04141938a0911aa14ac2f48a06864f14bc46a410589fa04145048f1b0e1a187c505832700560f3c6af856107ab266c7f3894e864f13942b685511cc2082c90d899a820b282c27e85e9140e0c9c85e899b079e0a1401592570c3e1bdc16b8104864f1c9c2fd85e9140e13f4193802b109e0412193ca0b064e0f3e4a782cf1496266a1d4ce1d13350dfe2f48a0886d700042ec432794ba235218ec9c5064e0c7444043278aca282a18ec31d09c6235413685970dee1b5c30f84eb0a9e0bdc1bd8aba863b275482683010daa1a2436189f313360c3c50542a784e6207a152c083083509de407829512d907fe413881483bf498c53741cd81f614820cbcba5175202e48cd8617246104562b3852724a104162c18596814f0aec31d40a593fa27bc19389cc808f17dc736402f83fe0dac02385c7005e10d40ef883f1086029c41783f7063a20e4922882d014a20ec2df861d0946129c6138479106a412c5bc40a7805e011c0ef883f1086) (ReplayFast.packedGroup 6 0x447c86d40838a56461a02dc37f15fa1b247f8403d99ce12f47238e37000200f202cc09b012a2f9201cc03900b21c341b5405980b200e4772878880b31d5c3ae805b0e16396c02c821f007201143b487890b7a08441678a4a80bf0e1c53c405d854a3f0a02dc05b0eae1aec3b080b100b20b943ae405b80ba1d5c02f805b0d761d947e983a10106016401c84f501b61f840d3879081070e8435d80590ee602c4041875c80bb1a6405c86bb0f1a02c402c8759034e1d1a02cc0590072000401591af1fb901660158039000246bc02c808d0f110166069877701761dfc3b980390b9a000402f805900ba13d40b88159050a042c5868d87183208d47f041598072000402f805d1e12361c66c90e90015042e27984f500721734000805f00ba0a14383817304be072c6c340bb8072034c3bb805b00be02ec3fd88071dca1c3435d8795050a042c3f28fd3091e1f048bc87d682170ac43a540bb8072034c3bb805f00ba042c2d3844f0e1a1aec0ac80bb0ac2154a0acc05b00be1ff43c880230fc23f4c24787bd247a1f42085c05f00ba155205dc5cd09ea13cc0348c0d164e152c6a08173017620742d240d380be017475f40bb8072000402f805d1d52361a05cc05f00b240da058c05b00be02c2059c21f0a0e12fa058c7651fa61db2046c03900be017483f8ee480731d143c285eb007101f62da82c71c12035422340398eae1d740468039016202e42f480b300b6016402e807d0116050c5ec8b0102da087c0d2839f23660bac3158734817300e4058805b00b2017405c8bd9036648aa05cc03900b2017405c82c117e102e61e880b1001e02e439981dd0de102e60a38039011a02c43228147100a17a405983b101723ae4300922a8167003c02f805900ba263c1de8bed04860bdc34a821b042e050c18284a10b56302460d8e7b182e177c40388030f561ff47ee84e30a6a4122058c03900be016405880bb05722ffa058c039011a02cc01c80d301622c2c0b740b18072016402f824300ba2fb41608c090286087c04685e90161034e046803900be016402e80bb17da090c160821f028630242f480d30163016402f805d17da181c2618c1b182e177c058880681a700e4121805f00b2023402e8bed0582051c0a1821b0586020445d805f00b2090c3408be11276042c25e8bd1182e19f40898f0b166502ee0468039016702ec2dd8b6b1c3a0e4405940bb87362dac05d8e1d03b9023601c875d0296069c046814b0486016c02e805917b2086c10b8159205a052c121816b00b6017402c8bd90436085c302816323664a9c069416391620e3c74c4159829605ac1c283891162023406992f7031a1dec04785c71dd6144489340d3a05a4bbc075408d808a05ac39b818d15f100e62f4803900e2023406980b102b2266c02f805902c61a5c0c740b180b6017c3fb87eb0f6a02c47ef80450d2e43043e4415980720234069806b00e2021402d805d02b21a5410f83b30ab6335416486430eea332c2658cd682b3017c0f587ad1f421ec2069c05b00be1fc440387e50f2a3ffc35f86e1050a0b2c808823509ea12da046c03900e2034c10981c50f6605644dc83f3011a0b3c898879482b300e40698071042607143ca803900e2069c30280a10886153c24f408d80e2084c035805b00be01746778cd519ca08d41198261011a05641f18be2811b16a41a4808c838b01c40f38071038a0fdc3c541c580b6017c02e8cef19aa08cc0e28cdd19ea163c6794213876628d451641e7834e181405084432455034e01c807101a6266c0ac81e72455034e24f8445088602844cd40398bd200e4069814b13360514109814b00e216b2109c06b0ab2157c10e8a3d1591034e2f4807100be0164069899b02c61a5c3ca818f875a1e2a0b1c78f0d72016c02f8fff0f11034e01c85e900e2017c0a1869501a6128c26183eb097a01140b18583031e07ac40087e50f821ab4875857d24221dda0f5c05b00be01641d684af0d2e47643f1418f80b6017c02c88070fd61f241d68fe3214d058e02d87af0fde1fc43fb908d0fbd034e01c85e900b6017c02e80d30fde1fc43fb87df201e15943768fd70d821f3c7e9804513a9034e038805b00be01642c180d30b8e01140b188070fd61f241d68fe31fa5058e0b187e3095e1f920b1c05b00be01747ff84a70d7e361434d86e1046a0b0c160821b1fbe12dc45d870709f1034e05880d30efd02c602d805f00b2201c3f587dd075a3f8c7a040398bd201c401c85d501620e6c1ce808b00360bcc915815c81a7017c02c83ad095e1a5c35c87d48163160c0a585a8807302c43128039092e2b242e48e96807302c411a84b30bd205840b1806b00e207ac3c4862501a600e43c840d3831e11f42e3872d08fe2dec045862c8073063c05d847d046a18942f483b300ba00e43bb85c515c6034c1b688e90aa100e60eb8a7100721e2a0f5c06b028607ac7f38f73149500e602f805909c21a7418087c10f6e00e43dc40b18bd20ebc10980b11335084e0358143043e18240f58b2281630ebc31285e900e2084c05885e90766098c29c4213875e13d431285e9076605841da8393003a006c1ca82ef02ba0e5c0e291970426091c0cf857a872f17a45d4823a87270ebc31285e900e202c622d823b01622b245d28396816301ac03880b118f205141c98a831cf9116e0b0821d003e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2014c4f300920c2c014808b108a23bc4fc886701aa420c86a408b81a2380a043d21905e100a604380290bd200dc4454087805217a4279830b10ce27e40a382cb042e012453482d304a605dc108402989e60c2c27a80490bda00a44fc8a6910ce051c1658217046a05ac0b687030316037c03c8b0b01e500a610a804913f200f42f48028807b054c09b4029810e0b44169807913f20a1427a803d0d1e16d406a8b370052169201ec4f5248a17b48e080c905a20b4c03c8285069a13cc17b82150552022c04b827508ce426c2cf888b007a0fb400083670212246204bcd6120e1022e2db82310b4a158409f408789e60c2c27a8049108a23bc4af873b13f2085c118814d00f216941568029930e00a203ac5e91115014e02981b7025d016601186cd042900f65328343146e02740db40298ac207642f68875050a00f422480450d161dac2f484bd02aa420c15d80bd01fe038422885010c62043492287ed01ae0f0c2b9834307be014c8388075010e00a446688a702b6025c12a800110ca0b6c21380590656326c04f8d54807b21d40ec85e9057604c483880f9007a11447b089f9073213ca01ec8750bd20aec09880f90b3a17b40458343019200f44fc815701da014c1289130807b0f941f583e90aee15842f69029007a0b9c17b813f0b86107c45e413f9146112c35386af1cb61c541b585e1117900f67598101007904c62ce82850bda077c07f8451027e0d0c1f28053077a08d4352813083df2174302824e83d742a410f855f13f24412064c0c910f6051c4fc8358819301f4386836b03d603240f789d481930a1484182cb2262017410485cd01924064068c29301a1082689882cf0e1a0dac391810513c23cac2f48abe83d70a1489882cf00fa1c341b5872300ba07ac4f085e9143624dc85f41eb920a278485f89d880fb0a1402e861f00fa07ac104820b043621ec971806324563bc480085ed0426128c56a8ad9159a471c56b42138bda1e6c48283790aa508260f582850596052c43d41ef8bd6277a0f5c07d050a01740f5836b09ea07640ba870b1cb6187c0f789d924ae27820f7cad9157a24ac56141eb83d617244ef41eb80fa187c35d82850b6a10a44df89d900560124272817313a61434733407d8d760a142e6807d02f2277c4df84f5020a03e40b989d10bd6274c01590e713a905e603e828502ea00da05dc0bb0849052601b8149182605e20a4c0370ba205240bc803114ae17b420287bb07fd05e60e2802306a1052601b85d1029200dc2e8835105a20b4c0a58f97045605c62f680308293008c01840f78ed601f60ec8b54806f00dc922803709ea17341b5870b0d621c4c32d800101ee05240b8895b04f20c6407a81d71296251445f807d04da18547e3820882e3076438b414981ee03d40a48a5b196623820a4c179029205c4015417981ee03d44a3894507ea32cc45f4171806e13d40ec831111e905262dc803701ee03d427a836b0e16396c38985fb0e1a187c000925f20ae4ae425182cf04d605240ec81eb086e101c24d813304ba065410581788293251c382894481ef00dc00085ed064e1a2c53f9285097a391a03ecb43129900de0008de5006e47042e882bb00fa02142e6836b0e2a1b3c27a838308da003c0ec924d14da0a6407b828f0262420c0ce8063250a133a01bc07d010a13d42e6836b0e1a1aa4000814903de03d401b8a5706c648bc59c800b03960a7c0b9403780020dac03e80850e1a1aa40a481ef01ea13cc17b81710b9a1c2c72d802b04263cac4b382cf0ac2002c60680690a2e3ddc01b91330a99084e1b5870d0d52274422584290b6a0a144cb41ef8e2a1b3c3858e5b0e2617ec08d89c103de4a0c015420585b240820f7c9c1237a1b9203ec07d0b9a000427a81ef040a11b492682931bc9081603e81ef0b9a13cc0d4829f1f6507be03e82cf0b9a0dac38686a90002034414985170ac239840a4407d80fa256c03e820503dd084615d80d0840b21b4199894283df17b407a836b0e16396c38686bb129a07bc4a5407d86d61c34354807d029217b407a870b1cb61aec102807d13c627441b5870d0d524722102c1ef064a274a0f7c4ab24a61d043018e4e829327c48a989e080fb01f42e681f909ea07642e6836b0e1a1aa40b9866b04b2052203ec5cd00fa07bc007887503f30a144af801d02e507be03e886d0562250a03ec07d03de256c4a584ab129907be2f680f5001e22340f5c1e709562344217802b1496265a0f3c8d3085e00ac525899880fb47042f680f506d61c2c35887130cb61c34354800100fa27c44f088e1137a16f45c28eb506a60bdc27d81d704da082203ed1c10bda03d42e6836b0e16396c000925f0e5600ac2b085590ab61d540f781ed00fa079c7f3887483cf0dac3858e5b24be00ac000872b0ac2156c3b8822680fb003c113828500f907162e88030836710542794039807212b204fc039013d04d61a7899a81a30344279412f968e04bc01740d19bca17340008e8b09ea1184185866b210603440aa895881a303448a28983026a00ba0d2c1b51a4902fe2e692f5017e14520c7d12b03e1058e6b58d0282b34a54945410b93560bf458340d39b2a31646ed40bb817607e41028d6c8177290c6dc40b9828e09c2058c21f0b1a404204dc30120824a4a04acadb21e9024e2f6814b009625844b28092811b) (ReplayFast.packedGroup 6 0x11c0c085eb010a0fec15c88d304da034a0c0c15713ea13cc015815713ea011c2e485b5029a06042e485b50792004c88d85eb024a0c6420e85208303055c4fa887f2032003c4a6414d82ae27d402385c9238213cc4f58707020e05344a64157808e4b0446989ff10fe14dc0c0897b0dee1bd436b8e5b13320694042850913c6055c4a681a9843e292c06a8a17047d055e4ff887f0056012c0d69115008a055c4e141a58bd6011a0c0c9ff0aca00ac2b0894d1fce26620bbc62713c5056e2b2802a82af0c044e941098a52004a063c0d516d5011e4ff89990212031c0238549000e055a0acc071054e0a1497c8b4b21ea0a240a182d3045d055e14289fd06d61c2c72d870d0c3e011c92b89f713ea011c4fe836b0e1a187c36b80010b72042443f80e30c72274c82689c2818f011c2a4810910fe45dc4b14047808e253204fc071018e1e7404f88710026214463c828900aa168437e4153859e2e7a023c15313ea2664015887f13fa0dac3858e5b000216e410f80d5149608fc16781d7008d054e084887f133204fe70e8006821304fc01589ff13f627f41b5870b1cb616e482b82cf13fa079c4ff813f130227f44bf800102124ae209fc13f13ea21fc4a68e1d133104fe2738031027e27ec4fe81d706d61c4c2fd80011ea6053610f8998827f139c4fe836b0e2617ec32d870d0dae000443f8031027e27dc46989fb0b9a09b400a859b040e158427883ef03c6156428e82f722ca11f209fc6b713f904e606a833d16d504de0f18af680df157c08382eb072201bc27c4131850a03ec16282c70446050c047412f87ea004a089c2ff0025042e1ba837701e60cd4190410991862602070c0db03ae0dac38686d700020d4444186b721c222147c7888681af06b47ec40d18a3e140a046c0b5036d019e10c82570479016e046890c802703442f589b101a226f402d89ad002620b40d08991050a12a42f489b9119a09b40338d031b6e2c2c97b4067974a2e6c54f8d248027016c06880e1136a004c15c81811099016e00980451289004e4d880131379015e253805a8027251400989b300ae03444d784a7132221dc06b85e91fce087c06a8a4b047a26e42b088cd059e09ac29b806681af21dc06885e90056015c4d78945002626cc4dc925d1352035c0d6401381c226d406892e501a23a2c41680d109e6015c2e48055002606a467384bd05460a646618bb70212044c0d2401381a2233427a8055105a13cc2f485c918be03ac08592331f66409c0ef8c1509b609e4009410b850e1162084c0d109e6003c7bb9019232e099c97a405781a2042c08484f300ae473c1cc8990821726cc46680d1137a021443b85e9137214dc4c8828502960b2c1058945034e00ac0d68ac1135104264da80e181c226f207fce1d0165038646680ff137203844a240ff8bd20342070c56714ba09b4167899114960a14041802a81af14dc46640d193760dac3858e5b0e1a1b5c4a289bd10ee03444dd8991043e38744d98a4b01aa0b3c5b585f703ae000427640d580d60f3a068c9bd10ee26ec068836b0e1a187c36b80010056138c88a90e105ee075c4c886a313762644068836b0e16396c386861f00560a1492b89b50dae000488a85b90e2617ec4d4810b0f8e01944dc40d1805621dc4c889bd1376034406a89b3000e26e400780011e661c4c2fd927502b2021206ac3ab12b903464dd802b0bda26e4466842f137902762b2809c819b089416240c9843e0252063c27315a1027e0728244813b1ba439290c4812f00048c2408b933a00044ca863f132501de71c8e47090a33da029c74f1eee13ca026caff06fe275201ec7070a0900a64b287ca801301240048175005100ee0038874805317b425e80070bd207bc43a4009800e17a44f5801710e9001e1428029118e013401e85ed000e0f7430784c3087a002424f85e902a60aec4fc807700aa0cbc01740078052013408288c7007a16242f482bb0076001c00b403b80520fac1f38049009a0414581803d09460aec01d8a1b0002240a026c03d0bda00a40268053012e0a1454f83eb0bd20aec03ac03b1042286a026c075005100f6014804d007901d6045828d13f201d2045c0490bda2a7c1f383eb181a2c0a026c5e9009a39dc0f78f12809b022c2f4818d0bda027475084c3036e0f9c00b804d06e90276045818d0bda12e40f787a5036e16940828986811706342f68051097a06dc2f481ee807b00a42f6803d097a022c4fc828d088a054c4638908812f445c28c83eb153d022e01485ed007a12f401180510be20924045840507d641442d2849f1d06054c27a81550d163a245108139053a0a540fc408b8bda12f41248fcd0ec5014e2f683e7153e16c414689f909e606a459f403d809200f2014c049005200f61428174805313cc0148075007a17340d4403d805213cc10a85ed050a022c01e868b05da1c1c91582a1052e005c74482e3012d00f6169828509e613d402485ed02aa00f404e82cb028e035406680c70f3e014c13a898706e208f204ec4f502aa0b44169828509e601242f68235060a17a400b8b4b1d661dac150879f01ae1aac04bc055036a0f82045c285005213cc27a8215009217b489885e9058a005c10b8231046a021c0458155018e05345a58a711d65022e00d846d1182055a03ac04900ea0a14581407589e6012401b8399001e)) (q (ReplayFast.packedGroup 6 0x192039c01508ae01cc03380db002a00042e880e514f501ce1b5870d0dae000400a81d7200a13c2032c36b0e1a1b5c24a400582a6019c002836b050a1c3c04e802b00ce00540368045000a27042de806d043e019c273828523fa404403281a70271019600a806701b60f2c0eb9005214900160028067139d00b621b8ef0800b054c0168067002a01b4022813700023ccc38a86cf000a2a64551820500e50016799870b1cb61c3430f8067002a139c0368045032606a41418181094600147f580e100ca109a0d4c067002a01b40228193050a3ccc3858e5b0e1a187c35d86d7059e44c4162813b041606a487080050802075c2ef80db00ca052c4f48ed5008d06a654b8aa11e82011c86c889e8327064c16780dd81ba44c20c9c283094608520c0ca970bfe2a8209bc00100da292c16783071cc101ce54c85ff154500b62f680f4802b000400a863f005a0054039813702a7019c4c9413780da0dac3858e5b0e1a1aec36b800100ce0a14525821f20220b3c09d8d5f0bee15842ae83791fa6011c0d390ef01b501ce016806d002a0dac38686bb00ce29041429011027622840d38695256e011a016c06703260dac00a802d0e1e264c142802b00e602764e785b9013901ce0398992805b0dac38686d70002481c2d383010565005600a806703262a3451d8a910b720dac387806d050a02745458a4b02a63f9a00ac19313ba21ec4ca81a9002a011c015836b0e1a187c18789e0802b21ec4ca81a9050a0dac386861f0d761b5c0008015026e1f1456c84e3222a0dec86d802d05f2082c0e082cb0866495209bc36b0e2617ec3868001030200aa00ac87b132a06a4142836b0e2617ec38686d7000243842769069159a2b642d3892b157a243c00a81371e7106a6142806d06d61c3435d86d70002404406381a702761a540eb804706f23a94276419380020dac38686d70422075c0338221153a00041b5870d0dae1c2c72d806d09ce022c43c819303521252110c00106d61c3436b821103ae4384036870b1cb6019c273808b10f6064c0d4802a842317b4036806701b60dac387800109ce022c14280c70326021401582110c7e0884876804684430a141b5870d0c3e0ccc2e982cf0bfe2742108c7150d9e1c2c72d870d0c3e26fc543811b008e174c4e0419380022ae2071c30d0cb902b6142923123fe100c07485ee813f087c108406780ce027c03680ad018702144468221059e292c43a409f8bda019c13780ac812f08741144067815a0dac38686d7000201b42738071012e17b41e081d709e20bdc033916523363d4204bc06d015a01c41b5870d0ba2021406182210bde0b3c3ce8a4b013e265404b837f0852011c0c9841a813f027c03640c380da02b41b5870d0ba2030c023837f0bde278404fc0e3013d030e2e8838d00e20ef42f7859d22d102b61b5870d0dae12540eb861f005601b42718001222a0bdc2eb80ad01ea15e444640ad844e0dac38686d7092a075c30f802b00da138c000911505ee175c056802310e902b6042836b008e21d41428059111a2a1c253887b01860efc21480ad0771089e1b5870d0dae12540eb861f005601b42718001222a0bdc2eb87130ba2089c2f683d4844f17ec2ca888c844300046af917d0ac20882111c499008d024e39b804680db01b427385d102e101b6036895b10da25244a1894f0c4200041b582850c7e2a1c0238581128d01b64a1822309ce024c43689431fb2089c0368a60812721b44a18011050a024c0238ead02960f1a113c093008d088e142911b10da250c0498b05008d024e4ad8223044e3ccc4368223044e139c2e8870d0dae024c17b915912a6019401842278a6617b44ab42239286253c1b58285094e24ac061894b08524462049c9431f5e252c822892a8053024c0144221a2d2011a10bd0a1008d084e02c8158842348c40c140f7850a03dc841420988a60c7a103c5e9083907e6095805483cf2d342428b9c833f067c1b7801283c7082c15a41a589e601241cc41818c3e1b5c27183472229040e84c84888023414c008818110d900460c081030816103c00890551de616cc0d2815f0372062c0e741a59f2200440c08103081612f441281a5008d073e1638942834b256c4a78911094e34920cdc28f222d0606189810320a600442068ae1019e01c44288c1f16e20a22081c313002212447b883768023004424883132356060478783768023415418980cf209e46ac008819b062613cc0f04011834a0c4c20684550b5e16cc2b5910d0022088410e81cf1122040c01882b907ad00462b581d514d600420d2c313235606040d291f50c8d069618991ab030211542d985af20aa413c0d281e303da2bd432341e3819e236a0d2c181019e0c4c82791ab1f221bac8a1419b8d5621d20c0c313019e413c82a86ab033505de2b483db24cd041e7a5810682af108422b408780c613cc2f68975010e219c4638c5f0989033606688fa829b004c029841d1eee2482069c0d51d71011e02385e901a6055c27989f481a727ec0ab89f511a609b402382f701a6491418c8013138611cc37f86cf0bd64914009808525ba4b9401740d381a6055c4fa89fb008e274c4ff8565029a004c97285eb023e00bc0bb8084829b034c4fd89ff0aca011c4e988d304da150c2cb86f70d522664194922a81a7034c142899881a727ec015814d0026) (ReplayFast.packedGroup 6 0x1fa203ac07503160b541328ed7001901d60c585ed016e06dc1e982d51ff229d413290f504761bcc238836900e900ee00a802d808a00b4038805f004612f410a898f25f20a24071402d80be00ec015800109c6040c0228285005a025c023802b014a00c403786bf0d8217041bd86e10e52179483d85548207011403e403b8aae00ea000c0011425029600080a481ef000450d40f58002229a061c001120d02e60008b1c8167000456e40ad8002226a055c00110d1029e0009038813b000417d40978002104204ac0011535022e0009272810f00043c0407d800227ba039c001151d01be00089cc80cb0004552405f80022692026c00113bd00f60008546806f00045594031800228a2014c00112b10056000888a801b000446f400b800228a40ad83d4800b0b048ea4003886e011a000c0010052001427a81d90016000a000c00100162652001c413032a021a000c0010016000c00a899f134e09b408a400186d61c3435480010052001401b85d107aa005c27989eb13f20b7417b85b51e763794023800d02cd0016002800b133900a64a1800b806e0194005803109ea00a470e8073007a3d2c037403d862a017c0fe81308053174401b806500623874014403180ca000c01b809d043e035491891fd1d72212c3d285731fcd002e01b800300ca00f400581a7043e031c9188f8310960254554400b806e019401e85d1006217b41b5870d0d760a1400a80130a8a001402685590ab60de4112817500fa3b040458a67003e29ec0058ade811700f414280150026151401b8065000a25841c88e0918c60aac14b8de880fb304c16380470556480a026c03700ca00f42e880310bda0a1400a80130a8a00142b0804d059e304c33292bb05561cac4ad404d800a357c4c5403d806e000c03285d11c3a005c03e89651096156c13488ee806f0014441806510da00dc2f684f510ea030c07c403780ca21b400180b310e9002e1bc838d008e0aac456400380060a1404540038016000c0e2803d000600dc00580650bda17342da842906d6025c0a48b14807b029c01b80650b9a16d4214836b0e1a1aec0058005007a15c452b916906f2013402340a78bda00f6001800b0389000e0058065007a029c0558002814f01942e6808b0b6a321c34a80a72275022e002800b133900f601e808b0109029e34a821f1d95022e01b800b000a022c25489e68117002c09c403d80ca00f4005836b0b9a16d42148037000a025c045849720222672045c7150d9e1c2c72d80050115025e38a86cf0e16396c38686bb000a011c155848706f2022e52b85590ac245b45898aab1bd62c82026c2ab090d00f603280370b9a002c1d4803d002244fc5e2856a807b17342da842906d61c54367870d0d7600140458071007a025c02382ab009a3a340814097812e05ca045c0050b9a16d4214836b01160b9444b408b8116011a01bc065014e02ac01b80ad043a05d2045c70b1cb61c3435d8005011502b603285d106c617ba055c07f01120864575403780ca00dc053800b00070ea400285d1133a220c7f38a4b043e03543c18003015a137a053c00b25c617342da84290ba2029c0b880051309029e032804706d6002c00280ab131500de01b800b013900de9719179257600da045c8b70606021201bc0651552022c005c065006e317c00584f5014e4aec9718155020d029e01b81b30b660a143358341257a021e00980150ba2015441582bb0ccd002e2e88065006e002c1d48c5f09e6498c0ef854b127e25a40f68069178a30543fc83b108d60f5c26f81b10575002e032803703660dac38686bb18be117c000800b09fa13d42798a2b00a6498c0ef854b127e22ac4b48f4b037a07b42148c15008e0de46628d8b1ada123412581e880a717340a68fb3051e014a03ecefb09e9002e03284f506c63d2c2798a5705d613d41b181cb003e15c410c82310b4a0f641d88e73010e002a032c0a70ba201f403280b90c42001c00789a7132602140158557132a435c0f780468173029c03e806500761882053d1e100fb03d4053807d00ca003c44640a780fa019407a80a702f2269a053c0a700fa17b41b5870d0c3e288c5138a1d21ee4a2444689a706f2078a053c065008e01f42f680150ba20dac386861f014e00dc05c83d500564a3c50e40b9955e2ac4556826d0a45029e03284f501ea076403e888d00fa01942e889a7050a05e40bf80a701be02e207ac07d12b5036e327801280fb17b406d801480cf03dc03e406580ca019a070c5f9008d01960028a15002a019406dc0f5085e00aa032c5ed00c90276002895080cb036c032809d01c20dac142870b1cb604e409b80470666052c1679015086104e60028a14826f1c3c00284a712563ba425d8137008a2a541bd8af0826f2b1c1bd8a8881c30a1410940db800a13da04ec0051401019e002888280cb00144ce4015917e01944658015000e0cdc033407382963da2036c60b008d019e42d800511ae23542f688dd117e232c70e836b0e16396c470802b0b72415c16b831a805300a42f74065802a216c70e88ca802b235c002c06503ae01cc0368015000a16bc03384370b6610845868001086a08ec3b581d514d629442f6859f097a00ac14d8818800b082c002836b002a01cc21b804700da019c210870d0c3e0274271802a813b436c015406580e6005403680670842))) (q (q (ReplayFast.packedGroup 6 0x283429588d6810f14dc28f88d880fb105c50888dd0a4a286203cc5eb00f10196084806511b901e607b810900ca17b446e4039805a00e201ec34d0079004e1aa801280eb0d5c009407386ba004a037c3610025010e021801280cb14c400940638a7a004a030c35b0025017e1af801280bb0fec009405b8a86004a02cc535002501362408446808f1204261403f8902057201dc49b008d00e624e80468063127c023402d871a011a011c145008d00560a58046801b1114023400b887a011a004c2850399001e1768208800300041ea805f000e018402f400180be0024037800d008e162c01d800100460184026802b001641cc34140098062162c01d800100be0184004802a801b0034037801505ca017a00ac05f005600b4006806f0062162c01d8001002a035c29a80590026013401c807d0b8210ac02d4039896217ba016c00d00de00c401d800101ee0344016802b035a0052016c38d05ca02b44c7851325d1003624083a1005a003402f402d80be00c407b856700760004068806f010e008c030804d014e00ac0e986ef09ae198c7fb83f707e20fe40c2824d0071008e03780310b1600ec00080610056002c271805d0026011403e8acf008e003401180f6801b00340518031007600042c5803f008a01f42e08061005641cc016400d806200ec000806f009a0184015858b007e01740098063096202141fb8baf0019018e026807d0b8210ac00a805b89c60c3c37486e10dbe1c9c14085f920ad00fe2b08fe7001500ee018803b00be01941ea805b00c200ac1ea806f00920414279807d007e491c023403f80c600fc51c406580be00ec00380f909e9016e07b805f0062162c07f802b001a159c2c5808b050a020a01dc00f0029002600a907301ad001e00a800920ee082c0048065041e011c2f6803b009a021401580070002138c018913102b204ec02d806e80cb00242f680dc80c3087c03083d50012005434a8fe705920f940a187a520d615d2030c01500ca0e9403040658dee3874000821f04b625ec006406180c2011c35d803123ca01f4022804d1fa604ec1e64061834e005202ec53507ea00c417e86fb005601741678a4b00bd017629a83f50fa6169c32540598022004c3f687fe807f052c00a402d89c613ac87e86d506f2396c80e8fea804710dc01182cf0a3e115417b830910ce456426b86d509461b0c7f5837921ee03340154023a00a198a010c36d0202004a00dc51b0025005e39080da8013002400b85ed0075005e00b82d300363ae413a89788037002400d828501aa428c39c8237004202c401f81c9052e3b5c0554021802e006c06a90a3050a017416991f68037032400a4009802a002400d80c68013005c00d823b047e01841398275001200ac00380010042011c1698f9702760134037837b0135008607d8015080a0ad200dc009002e17b4167801b03d600c41b180f70002075c27080a7010a13bc00a86d5034e396c5ee80468037001c00a801b0296194a00dc00903ae00ac0038001008e006c09d804d00de10b44be401b802e0b2c003828b03b9002601180170bda002400a8b0121ea0afc2d18058802f005c11982c10012019200bc0150042011c00d801705820024016816a8043087c00d8007002e004c10d80010056082c0ee824100c20084037401b8582002400d402d843e001c15e821b058209842f6860500d600b421880a102e60c8c0cc808f07c60f9c17a406582d60052010c4e306f6436c17e900a802f0b04004801700372c0400a4017802a087c01580070002086c1608261041617b416781dd048201ac01682d301f601e42d285610eea15dc2008bcf01ee1ba437081bf008e1b443938bdd016602e455b40098bda062c004827304ea017c047828504d60674167808d027e321c0008031010a00ac01682df015e013433a815920ca1aec30f806f00fa174c8c480468013017c01082bb0042002411e82c121120052004c2d10bda008414a8297002a00240c5806b0f0e03540b08071037200b47cb812d0436005c00d843f006d006e18e8012802f01e41ed8013064625c2004c18b0bda002409f81b701523ae400340098bda00840c58065016e06e40db8129001e0f4c00b82d514ea24e44fc826522060a5c0b0801b0c0a09c400485170696025c27f80f68043008402f40658e321692010c021002900de204810a80430b4403a85ed0316029401b81b9161602a475c823d057a04fc016805900de008475092e300a10086015858b042a48d4023809d069a008404b85cf08320e8a010cdd71bba2e44602837d06f6008404c403781a617b403a81ab027e22c41428059014a0b3c015802d015e030c72e8047013a038c04b8dd706f60254039806501e200da071c33b238502760008013013a0c8c6e18dc11712371c1b0848306f61b7403940c38eea1692057c9b70c45029603a85ed050a029402cc0c900b24ba2052c18b0bda02bc55a88b1027e049c03a80a5018606bc1b685a506420bb42b087750aea15dc7c181512056400469b80f4818702741918dc4814b055c01640758bda062c05b81b700ea029409080e300f203a4336898d1ef6397423b80c281c704fc07140a5831617b405b81b700ea04fc05280e384c20a9c11d81610ca502960c585ed016e06dc03a813f07a601e4074898d014a00b410f855c814b02dc7bd80130646) (ReplayFast.packedGroup 6 0x294005401d803a030202cce3d176e01d471440418342030a013c3e70b66026c89f4005813a00146358ddb008203ec6ed808703f2016402280b31c7e016c0318027009e215a02cc0eb1bb5013e0218bb08083376c0838c6b000a010430d8ddb008a02cc71f8045010e237402c8027015a09e44628db08083021c46e80051bb631ac06e804501ca02cc71f8059004e2182002c0411762001463581031bb500160028c6b1bb60114008811502563d1c0278f71013a020404780910196000c2298439027a17d404b807f01cd025e7078e23183a38f47198463074e23f2048c08f18d60454381809d000a376c095802f1e8e011422a836700a2347c7118e3d08c6068448a408f98d60454022811d197901fe6ed8c6b022a04ac0a0801d010e3d1c040807f008a0474027801106ce00dc22a811700d2023c2c287f9012e0b52002c041000a2ec201bc04506963c7421c8454800b31ac02080d71bb604ac7d18f71012202846ed8c6b0256059c01b8045023a2c3c15b8f471ee21c0c04e8fa301c6001424940e3813a416426c4005828205ac0d180050472012a01bcc6b1bb6040c050804102020284635804116ea035c0718b691d46142c0f080ed021a00da050cc6b1bb6045409580a101d703ac0b391448143376c63581151e8e04ac7b8808100fe013c7d187030082035c7b2804500220274149811721aa07c46a9823900320074001871d027a00fc2fa80a11222209208bcc6b1bb604ac0f681410ed642e449f411580822ec2000c11f000104460a7800082174b940004109a4560002083c5db000103ce2e4800081e3171c00040e98b8a000206fc5dd0001035e06f80d709e9037e6ed80df01e234c46a18b6903f603a206fc001248a17a46ed80df04f22b94091810081bf03cc6ed924501be0404081c12b0a5d04065da8b7503f62e0206fcddb1f46037a079c0011bb6491407685db2289037e11b8ddb01be04340b380f301ee3dfa079c0010bd2491407940df846e021c01b924503b203cc06f87c306ed03ce00085eb1736071a01bc001010e376c1ba8037008a0cfc15c850b0a7e03c46a1403786ee2e94079803705c2050201bc0010bd600dc07d8b9b0cdd03ee15c8000808331ac00085c91bb60ae4020837706ea0f24174838a81ef0f241bb40d781ae13ca06ec04711c1035e00081c91eca0c2c06b85c5228a1f0a06bc0010392063c2e49144808f011c6fd800101b617a40008ddb057200bc26481a11a3e2e6c16b8db0819b0a14163813b121a0052060c6650a81011e6ed829501b6030406680d70002376c15c84c9005e03745858e15008e005206ec02f1a3e037465e40d7819a0b3c06d859900022d940c8887d0b8e149c2da40cd819a035c16780db099206d42cc84c920b2333c5df8c8881af0b3c06080db09920334017859901ee011c06b8d590075035e26485b3001649fc4cb40478992129c02380d681ef2c2c326832c81af31b465f810f022234844aa8bb2819b000415c8dda818300046ed80f701b6030416784c90b32036406689d11fe6250436480fb0d52487c06b40cd81b6036408080cd119e06840218118819b036c06082cf01b2250407d800b0076128c26680cd229904060008ddb01820a4c06d82cf0b320a5406c85e90be632f450f894101f633c4384817a81f300042f489dd119e047c13689d70a6e25244ca8a4b2262166c015813b002a1bd42b283ba818303e408680d901b6132406089410342265489880c91a3d030607c80fb021a036406d84c91bf633c4080819d161613543658637022e03040bd86410c5e186422f84a925ee38f2080c1a11a3d03ee08681c281f300046ed80f7857200ba05ac0b51f7103d66fd8db11ace31ac5d88cbd0d263daa078cddb01c635a4101820116ea03a67d184e881c7376c0fb81f503e62ed47d18db481bb043c63540db813a021206bc03b00620f8c3dd40d5800601147bf90d1030608fc04481e50075034e00a92a0814f002c25184a70151028e2df85c113d1022e46e80d309e61f340568e1280e7016402d88d680cb019450c805b11b1017e039808b014e035402f80a3169d0356705848519d5029e037806103cd022e045806f00c22e8a045cbb300be3842039c08b0c7a01cc05340d380ba04bc47f40d1802a0b1a013c02709e5033622686c88193057c0da40c781de30ea061c4a51a4902e60009245040d02ce0fc801a811f000c49f40398006088a011c039005a008c448875f011d02260448ee6808f0664023406d8946129c03640b1801a27e480c40af9d2a0ee40bb841c815b016c02c84d28133026401840ab801648ca054c0150075029e6798e43090a38d2052c18d008d028e5d58485176502866908d19090a333a022c045150902762f58000813711ac0cf4099a54e00ea04bc019003a007c112855b0abe0f942fa40958016088a045cbbd11722d42013c02708a60492043c5e9000101e625280848053021c03c808b16490006000802881170c5c2c840878982021c9728e75011617a404a807900ca237400883170a4a14fc51a92c9162206844928af31a49025604392e51cea17242ee85e911ba294c13f81970175022e2e487f5086a011423d85e904f20a6446e8a2b1efe2d8a043c087012a0c5c04540958b1601e402d841d063224b2046c0d900fb000c22b407980f20c5c03e80870117)) (q (ReplayFast.packedGroup 6 0xde0898ff6804f000c467810d006e235c089802700660154001800d021a01648b58862806f043400684f3241e01541e480588053000c4678073020a234404e8331010900460868011013a02140d0801f002a00a401c8037134d00e60018994806f4854018c9971196000429b899c8053000c6398d2701de00345cd8fbd1616161c009852d1462108a011c00301022ee2008c10d003e00a4465804300b6004404e805517362d8200fc9a30006043402989dd144e0054142801f0046027404281a120be246c4f6802d8036031a014c1a101b5008e001801f021a0a1400a805313ba289c0ce800d143216fc02f85e30e461aa4833888913da0274042891b0035007e1678003144e2774444801f01b500564ab8003004625444a48f79013a02144ad886d1286188400a86c90e4611d4012811b014e252a00ac94310da1aa48aa90671d9e251c4a58015001600b40184027800637c48b58c548047255c0118279002222fa011c09d0002256c00180850342252490a894a8037005400b90110035007e14280d11dbe033200dc00b002a00c47048098802f000c086805700e20054003801324fd0046086826d00aa010c5c14007802a05aa001c09d010e0114085800300220154003800d16da006a003c01f000e005c22a4007803e000c00880cf0fda03cc003838a803f021c04e80030022033c08580550fda011403e845d08ae184c3b5843b003e006c6c9802909160edc0b78d4500ed007e079924e802f021c04e80030022033c0858055008a10ec1e48017015e2f1400f4003813a021c0228049004600dc5d48ba5098a0104022809d010e00dc5d48ba5098a09e4013810b01e6000c03e8093007203544084037810e00dc5138049004601d404e80850342340c16b9064809300dc043804513d9010603a809d0082021201bc10b013a021c022806900ea008c01b80890c26014403d807d009209f406281630b2620f201bc06900f200dc07984ab000600e422a82eb071500de034802300ea00dc04e8e471a4a14dc0d088d48047042c04e8b0b004501ee04e8087008a3ed4309808d000901e601b88e10a6e0274043826d139e02141fb8e3f114a36e203ac10b005d01a6085804513e200bc0228037013a021446889c1034214dc13683f708821c0437f887d132e19ec367828505be13440704037804e011401b89e6804f042c04e8045248a015434580b9004e492c00d8bc50266067a01bca150b82042c04e8085165212a41168165133a00ac1678a4b12a1009e085809d008a491402a80b9003601a409984f2804702740438045001a4bdc40481b5006e008c0108375004d018e0d084c71fe5018607984a30952129c4f6800b190200cc23c405f8ada159c2b0802b00c2021c7f389a280b309dc03f405382ce01fa027c27f00fd01366a9807e80933d1c03f403f851e01fa01ec29100fd00ce14a807e804f027403c805880433dc43818b088027003c285807a801b01fc009809d010e03ec5cd81b500de01fc010809d01f606d4026808116160e040438b9b00260674964820d25ee102403f80e9013a03ec040837506720ddc106808709fa139c02484f513d61f0c49f80bd1d9a2bec006914524d205b493f8ac504f63d347c9882b010a212403b852d007a292437183fd1635008603f804d01d2027407d8b0b036a021c5cd801300de008427a84f300a634f40cd8fb2804301fc02680e9013a021c07d8b6d00262e6c0da806f005e0c8c010808116160e0402785b3004e0b3489f809518be11bc02f80c9030e058401f8eb90b0a06ec019852d0136018c553404f80fe03a404e80fb010e2db40268013173606d403783230042020458581090b6a0abc0e882911342319c0279113031a3dbc7de8096809f02ec045404d80fe027407d8b0b036a021c5cd8013009a013c037c00f0a1d013e0438045009e115c0528454809f011407485b3084244fc05f404d80fe004c0748087013a03ec585838100222c3c2da876b08421614034401381d202740438013021606d40268011161e4b2405085b50e0603da026c01302164a1c056402380fa0324049401982762c5c00a401380fe027404380fb04f206d4040801916da008c0ff8013117d008e5c18db100de36e200cc07f013a03ec0da80811616006419f820d00ea02dc7dc401980fe03a404e80fb036a020400c819b178a0dd41b980b70e0e3edc45d8942803301fc04e80fb16164bdc0da8381010e0ce4059804f003218a496c8069009a03f42c281890046062c0698718816701fc04e80fb161606d4040838106ee02dc7db8a3700fe13cc04e80fb010202cc2d981ce816701fc0f0808704f20302027c07f013a03ec040808704f2013c0f080b30183074423440b380fe03ec017807f01f602741e480fd06ca02040438279117e2e64517852d00c3021c4ab404f83b613d2009c07f01f602740438b9b16162db4021804f01762ee414781ed002601845d38ba102ea34f2056c07f01f602740da8b0b008a02b442880cf068a2f12056c07f013a03ec585804525ee06d40438b6d0142032404980a500423a5402f40a580fe03cc29d8d3d0335028622b92a102c2044204dc32311ba1f342e5409780fe03ec5b68b9b1c2a04d407a409187ee264a047c2c701a204ec58d40819ee214bc5ac4035806a255a03fc0f301bd01d6078847b08ee) (q (ReplayFast.packedGroup 5 0x6086809d010a002444488dd03420004007c0430006008c0408065001a2d7a000c0030012001404e8085034204344448081000200346868033169100060018009000a02740428a2713ba004c4f680011422043444480810342237406c8a190a4a25cc03085870c6500260018005013a02140868009111a21ec82c81b510b6004c43e826d00c6017400088830a6e349a004c00f117e002404e800f12b6004404240139e4a043c8324011806a068452e82df20ca19e43678475099e128c4a5895300164442007c005013a021406c810d001e2384136806307ee273c038892300dd003e0018005013a021406c810d00260054007856f229a011c00584a30076088c1d9816f07021cba007c003013a0054042810d07de01740008081041a0ddc00782f70cc6004425184a7042e267a00ac003010a043400b80150cde2e6c03740178b32018c13688d0802b0fdc4e081a120c9004e002809d010a03642e0801301462344006826d20ea4b440314013802216fc04e8085021a128c253800b012a02a4009800d17360e0470a8021009a24f446c40138006001404e808501b241d40b783b30122011a008c09d010a068404284cf0d8e1b4c72d867b0bce15842b2802b05be09b47f388ca801309e4086804300b6015401a8b86800f00344cf4005813a000c008810d050a0014004801f002a02140038a4b01fe404404f82cf03ae003c50f87670caa0064442400f91ae2974506400780060214008810d050a014c0028009002a2ba400388cf11b2189c0d085bf10b61b9c00d88d0800f000c004800515d20214008810d050a014c00a800713b21954313891b13d2006c4424007803e00ac004800515d20044142826d010500160018009002a004400f810d11c2001c50e8a150a5609b407f802b0afe158c63b8dbd01de065c04e800f000a192404240078006036c26488e1003e14dc0048015021a28744f081a104da1b6c00389cf173606d40098c488013000c00a8011013a0034074810d010a0a140d0800911c2233c90a88d1123600b2004c003002a007c0088027013a02140d08285001a09b40038537001247044eb8a15002e220a004c003003e003400a8011013a02140d0826d000e14dc0868037001200a41fb80ef000a065c61a4037800626fc4eb917500ce1b22014c1a1050a00248ba83f70d92018c35482cf1d9e0342004c003139e271c48d80b1241d001e001810d002a004400f8c3d1a0a03bc5d28ba9032e0024002866f00d60fdc00389bf1236273a013c02700b6010c08680551771009e001828501d223844678029004e0b3c89882c51496082c0158565006e235c0d28ecd03bd) (ReplayFast.packedGroup 4 0x43810b005e027404281a10006002404e8011010a0004167800513ba27844ca8285003a0b141638733028e050c00380f907ee26fc4028948800f000c00288cf00220274086800e800b002400988cb134600540028007001a349c22f803100b5001e01585650afe392c295899e800b004c46589a3000e00fc01e801500120274042800501b2043400b899f001a17cc02d8055101d001e0098009002203c400280d9002a001c00585b4802f14ac02f83c5002e01b44c940179662133a003c09d010a10b4253903f163e1b1c09d8e5b2342001c0b44015934e004e04e8085002200041678285058a0b1c00c8013043e256a009c01100020b3c14280d10012027404282c700322384513826d0276001406c810d01e200ac0098a1d009e15fc29582b70ac636f405a8d2a80270274025802b001a041483a8a1502fa273a008c009013a021400082cf021a2234444905910b621b443a9131050a3f9409d802b04da15940418b1901562212004c001059e043404e808500122234444905910da21d41428fe510fa08b401540098002027404282cf0012004c01c81a10021004e000809d010a002416781a10022269c04e8085085603cc25486270b8200942b0805f0d96267c35a900708c90046142808e8013000c16789f113a206844cb80192261)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31964 : (runProg 6 (evenMask 217) (s31964,get4 s31964 0) p31964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h44 h64 h66 h69 h84 h90 h91 h96 h108 h113 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have good : Claims4 f s31964 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4711,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z983,(R (R Z5397 u26 26) u90 90),Z983,Z983⟩,⟨Z2057,(R Z6996 u28 28),Z2057,Z2057⟩,⟨Z3351,(R (R (R Z7792 u44 44) u108 108) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4945 u14 14) u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,(R Z5704 u127 127),Z1235,Z1235⟩,⟨Z2295,Z7185,Z2295,Z2295⟩,Z3642⟩,⟨⟨Z523,(R Z5142 u84 84),Z523,Z523⟩,⟨Z1729,Z5818,Z1729,Z1729⟩,⟨Z2620,(R Z7421 u116 116),Z2620,Z2620⟩,Z3832⟩,⟨⟨(R u7 Z722 7),(R Z5289 u22 22),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z6834,Z1894,Z1894⟩,⟨(R Z2873 u127 127),(R Z7671 u116 116),(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4305 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4763 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1062,(R (R Z5413 u26 26) u90 90),Z1062,Z1062⟩,⟨Z2079,(R (R Z7031 u44 44) u108 108),Z2079,Z2079⟩,⟨Z3390,Z7822,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5011 u14 14) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1379 91),Z5734,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2347 u125 125),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3690⟩,⟨⟨Z577,(R Z5167 u84 84),Z577,Z577⟩,⟨(R Z1763 u66 66),(R Z5861 u127 127),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2668,Z7480,Z2668,Z2668⟩,Z3881⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5336 u26 26) u29 29) u90 90),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1924,(R (R Z6859 u44 44) u108 108),Z1924,Z1924⟩,⟨Z2914,Z7704,Z2914,Z2914⟩,Z4487⟩⟩,⟨⟨⟨Z141,(R (R Z4797 u26 26) u90 90),Z141,Z141⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5541 u29 29) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2125 121),Z7100,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3445,(R (R Z7845 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5061 u22 22) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5761,Z1487,Z1487⟩,⟨(R Z2450 u127 127),(R Z7285 u116 116),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3739⟩,⟨⟨Z626,(R (R Z5192 u84 84) u127 127),Z626,Z626⟩,⟨Z1805,(R (R Z6744 u44 44) u108 108),Z1805,Z1805⟩,⟨Z2684,(R (R Z7535 u44 44) u108 108),Z2684,Z2684⟩,(R Z4046 u127 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5364 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z6895,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z3030 57),(R Z7742 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4579⟩⟩,⟨⟨⟨Z247,(R (R Z4915 u14 14) u84 84),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5672,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2204,Z7155,Z2204,Z2204⟩,Z3519⟩,⟨⟨Z470,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z470,Z470⟩,⟨Z1659,Z5790,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z7357 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨Z680,(R (R Z5226 u22 22) u29 29),Z680,Z680⟩,⟨Z1837,(R Z6791 u116 116),Z1837,Z1837⟩,⟨Z2825,(R Z7603 u116 116),Z2825,Z2825⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z5381 u26 26) u90 90) u127 127),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6940,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7762 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4730 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z996 u28 28),(R (R Z5401 u26 26) u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2062,Z7003,Z2062,Z2062⟩,⟨Z3357,Z7802,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4949 u14 14) u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5711,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7197,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3651⟩,⟨⟨(R u91 Z538 91),(R Z5150 u84 84),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1740,(R Z5831 u127 127),Z1740,Z1740⟩,⟨Z2634,(R Z7450 u28 28),Z2634,Z2634⟩,Z3854⟩,⟨⟨(R u71 Z736 71),(R Z5300 u22 22),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,(R Z6840 u28 28),Z1902,Z1902⟩,⟨(R Z2877 u127 127),(R (R Z7682 u44 44) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4782 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1072 u69 69),(R (R (R Z5417 u26 26) u90 90) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2083,(R Z7036 u116 116),Z2083,Z2083⟩,⟨Z3417,(R (R Z7827 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z362 71),(R Z5022 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1386 91),Z5741,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2407,Z7265,Z2407,Z2407⟩,Z3708⟩,⟨⟨Z584,(R Z5173 u84 84),Z584,Z584⟩,⟨Z1771,(R Z5871 u127 127),Z1771,Z1771⟩,⟨Z2672,(R (R Z7485 u44 44) u108 108),Z2672,Z2672⟩,Z3885⟩,⟨⟨Z791,(R (R Z5352 u26 26) u90 90),Z791,Z791⟩,⟨Z1937,Z6866,Z1937,Z1937⟩,⟨(R u57 Z2940 57),Z7715,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z164,Z4869,Z164,Z164⟩,⟨(R u7 Z1137 7),(R Z5556 u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,(R Z7126 u116 116),Z2136,Z2136⟩,⟨Z3471,(R (R Z7850 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5071 u22 22) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5777,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2454,(R Z7290 u116 116),Z2454,Z2454⟩,Z3759⟩,⟨⟨Z632,(R (R (R Z5198 u22 22) u26 26) u90 90),Z632,Z632⟩,⟨Z1815,(R (R Z6760 u44 44) u108 108),Z1815,Z1815⟩,⟨Z2719,(R Z7564 u116 116),Z2719,Z2719⟩,(R Z4086 u14 14)⟩,⟨⟨(R u65 Z840 65),(R (R Z5369 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1986 7),Z6905,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7746 u28 28) u116 116),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4587 u127 127)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4919 u14 14) u84 84),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u71 Z1175 71),(R Z5686 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2213 u44 44),(R Z7161 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3525⟩,⟨⟨(R Z488 u66 66),(R (R Z5110 u29 29) u84 84),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u65 Z1689 65),Z5797,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,Z7367,Z2576,Z2576⟩,Z3805⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5233 u22 22) u29 29),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1851,Z6801,Z1851,Z1851⟩,⟨Z2833,(R Z7625 u116 116),Z2833,Z2833⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨(R Z943 u27 27),(R (R Z5385 u26 26) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2022 71),(R Z6969 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R (R Z7766 u28 28) u116 116),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩,(R Z4646 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4748 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1048 u22 22) u29 29),(R (R Z5405 u26 26) u90 90),(R (R Z1048 u22 22) u29 29),(R (R Z1048 u22 22) u29 29)⟩,⟨Z2070,(R Z7020 u116 116),Z2070,Z2070⟩,⟨Z3376,Z7809,Z3376,Z3376⟩⟩,⟨⟨Z334,(R (R Z4969 u14 14) u29 29),Z334,Z334⟩,⟨(R u91 Z1370 91),(R Z5716 u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2332,Z7220,Z2332,Z2332⟩,Z3665⟩,⟨⟨Z548,(R (R Z5156 u84 84) u127 127),Z548,Z548⟩,⟨Z1746,Z5840,Z1746,Z1746⟩,⟨Z2658,(R Z7466 u116 116),Z2658,Z2658⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5328 u26 26) u29 29) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1909,(R Z6845 u28 28),Z1909,Z1909⟩,⟨Z2888,(R Z7691 u28 28),Z2888,Z2888⟩,(R Z4399 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4789 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5526 u29 29),Z1103,Z1103⟩,⟨(R u57 Z2099 57),(R Z7051 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3427,(R Z7832 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R Z5040 u14 14),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1390 91),(R Z5751 u127 127),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R (R Z7274 u44 44) u108 108),Z2429,Z2429⟩,Z3716⟩,⟨⟨(R Z594 u108 108),(R Z5180 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1790,Z6723,Z1790,Z1790⟩,⟨Z2676,Z7496,Z2676,Z2676⟩,(R Z3974 u14 14)⟩,⟨⟨Z802,(R (R Z5356 u26 26) u90 90),Z802,Z802⟩,⟨Z1951,(R (R Z6874 u44 44) u108 108),Z1951,Z1951⟩,⟨(R u121 Z2957 121),(R (R Z7723 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4539⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4882 u127 127),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u7 Z1146 7),(R Z5572 u29 29),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z7135 u28 28) u116 116),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3501⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1590 91),Z5781,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7303 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z641,(R (R (R Z5202 u22 22) u26 26) u90 90),Z641,Z641⟩,⟨Z1821,(R Z6777 u116 116),Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7584 u44 44) u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5373 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),Z6911,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z7753 u28 28),Z3071,Z3071⟩,Z4599⟩⟩,⟨⟨⟨Z293,(R (R Z4925 u14 14) u22 22),Z293,Z293⟩,⟨(R Z1205 u22 22),Z5695,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2233,(R (R Z7167 u44 44) u108 108),Z2233,Z2233⟩,Z3560⟩,⟨⟨Z493,(R Z5128 u84 84),Z493,Z493⟩,⟨(R u65 Z1700 65),Z5803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7388 u44 44) u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3824⟩,⟨⟨Z705,(R Z5253 u22 22),Z705,Z705⟩,⟨(R Z1867 u116 116),(R Z6808 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2852,(R Z7630 u116 116),Z2852,Z2852⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5389 u26 26) u90 90) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2033,(R (R Z6978 u44 44) u108 108),Z2033,Z2033⟩,⟨Z3318,(R Z7774 u116 116),Z3318,Z3318⟩,Z4663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4758 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R (R Z5409 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2074,(R Z7025 u116 116),Z2074,Z2074⟩,⟨Z3384,(R (R Z7814 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4974 u14 14) u29 29),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1375 91),Z5722,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7244 u44 44) u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3672⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5160 u84 84),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1755,Z5854,Z1755,Z1755⟩,⟨(R (R Z2662 u113 113) u116 116),Z7474,(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5332 u26 26) u29 29) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u69 69),(R (R Z6852 u44 44) u108 108),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z7695 u28 28) u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4474⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4793 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5530 u29 29),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2117 121),Z7077,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3437,(R (R (R Z7838 u44 44) u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z370 71),(R Z5049 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1430 91),Z5755,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R (R Z7279 u44 44) u108 108),Z2438,Z2438⟩,Z3733⟩,⟨⟨(R Z598 u108 108),(R Z5185 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1794,(R Z6729 u116 116),Z1794,Z1794⟩,⟨Z2680,Z7517,Z2680,Z2680⟩,Z4010⟩,⟨⟨(R Z809 u96 96),(R (R Z5360 u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z6879 u44 44) u108 108) u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3019 57),(R (R (R Z7728 u44 44) u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4895,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5586 u29 29) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2186 u108 108) u122 122),Z7147,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3508⟩,⟨⟨Z440,(R (R (R Z5083 u26 26) u84 84) u90 90),Z440,Z440⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z5785 u127 127),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2489,(R Z7341 u116 116),Z2489,Z2489⟩,Z3778⟩,⟨⟨(R Z649 u69 69),(R (R (R Z5206 u22 22) u26 26) u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1828,Z6782,Z1828,Z1828⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7594 u28 28),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R Z4215 u22 22)⟩,⟨⟨Z897,(R (R Z5377 u26 26) u90 90),Z897,Z897⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7757 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4614⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z4941 u14 14) u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z5700,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2238 u108 108),Z7173,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3618⟩,⟨⟨(R Z517 u27 27),(R Z5136 u84 84),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1718,(R Z5810 u127 127),Z1718,Z1718⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7398,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3828⟩,⟨⟨(R u7 Z714 7),(R (R Z5276 u22 22) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z6815,Z1871,Z1871⟩,⟨Z2858,(R Z7649 u28 28),Z2858,Z2858⟩,(R (R Z4297 u26 26) u90 90)⟩,⟨⟨Z976,(R (R Z5393 u26 26) u90 90),Z976,Z976⟩,⟨Z2046,(R Z6990 u116 116),Z2046,Z2046⟩,⟨Z3326,(R (R Z7783 u44 44) u108 108),Z3326,Z3326⟩,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4719 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R (R Z5398 u26 26) u90 90),Z986,Z986⟩,⟨Z2058,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2058,Z2058⟩,⟨Z3352,(R (R Z7793 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4946 u14 14) u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1256 u26 26) u27 27) u29 29),Z5705,(R (R (R Z1256 u26 26) u27 27) u29 29),(R (R (R Z1256 u26 26) u27 27) u29 29)⟩,⟨Z2306,(R Z7186 u116 116),Z2306,Z2306⟩,Z3644⟩,⟨⟨(R u91 Z525 91),(R Z5146 u84 84),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1731,Z5821,Z1731,Z1731⟩,⟨Z2623,(R (R Z7440 u44 44) u108 108),Z2623,Z2623⟩,Z3833⟩,⟨⟨(R u7 Z723 7),(R Z5290 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,(R (R Z6835 u44 44) u108 108),Z1898,Z1898⟩,⟨Z2874,(R (R Z7674 u44 44) u108 108),Z2874,Z2874⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4767 u84 84) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1064,(R (R (R Z5414 u26 26) u90 90) u127 127),Z1064,Z1064⟩,⟨Z2080,(R (R (R Z7032 u44 44) u108 108) u116 116),Z2080,Z2080⟩,⟨Z3412,(R (R Z7823 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z343 7),(R Z5012 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1381 91),Z5735,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3691⟩,⟨⟨Z578,(R Z5170 u84 84),Z578,Z578⟩,⟨(R Z1764 u66 66),(R Z5865 u127 127),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨Z2669,(R Z7481 u116 116),Z2669,Z2669⟩,Z3882⟩,⟨⟨(R Z780 u14 14),(R (R (R Z5337 u26 26) u29 29) u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1925,Z6860,Z1925,Z1925⟩,⟨(R u128 Z2924 128),(R (R Z7708 u44 44) u108 108),(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4499⟩⟩,⟨⟨⟨Z161,(R (R (R Z4798 u26 26) u90 90) u127 127),Z161,Z161⟩,⟨Z1129,(R (R Z5550 u29 29) u127 127),Z1129,Z1129⟩,⟨(R u121 Z2126 121),(R (R Z7103 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3446,(R Z7846 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z5065 u22 22) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1490,Z5764,Z1490,Z1490⟩,⟨(R Z2451 u127 127),(R (R Z7287 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3754⟩,⟨⟨Z628,(R (R (R (R Z5194 u22 22) u26 26) u29 29) u90 90),Z628,Z628⟩,⟨Z1808,(R Z6746 u116 116),Z1808,Z1808⟩,⟨Z2685,(R Z7559 u116 116),Z2685,Z2685⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z5365 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6896,Z1977,Z1977⟩,⟨(R u57 Z3032 57),(R Z7743 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4582⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4916 u14 14) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u71 Z1171 71),Z5673,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,(R Z7156 u116 116),Z2207,Z2207⟩,Z3521⟩,⟨⟨Z473,(R (R Z5105 u29 29) u84 84),Z473,Z473⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3794⟩,⟨⟨Z683,(R (R Z5227 u22 22) u29 29),Z683,Z683⟩,⟨(R Z1839 u44 44),Z6793,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2826,(R (R Z7614 u44 44) u108 108),Z2826,Z2826⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z917,(R (R Z5382 u26 26) u90 90),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z6942 u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7763 u28 28) u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4733 u14 14) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1023,Z1023⟩,⟨Z2067,Z7009,Z2067,Z2067⟩,⟨Z3372,Z7803,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4950 u14 14) u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5713,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7198 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3656⟩,⟨⟨Z541,(R Z5151 u84 84),Z541,Z541⟩,⟨Z1741,Z5835,Z1741,Z1741⟩,⟨Z2635,(R (R Z7451 u28 28) u116 116),Z2635,Z2635⟩,Z3858⟩,⟨⟨(R u71 Z739 71),(R (R Z5302 u22 22) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1903,(R Z6841 u28 28),Z1903,Z1903⟩,⟨Z2878,(R (R (R Z7683 u44 44) u108 108) u116 116),Z2878,Z2878⟩,(R Z4379 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4785 u26 26) u29 29) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1073 u69 69),(R Z5521 u29 29),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u57 Z2086 57),(R Z7043 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,(R (R (R Z7828 u44 44) u108 108) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z5026 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1387 91),(R Z5742 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2413,Z7266,Z2413,Z2413⟩,Z3710⟩,⟨⟨Z586,(R (R Z5177 u84 84) u127 127),Z586,Z586⟩,⟨Z1773,Z6718,Z1773,Z1773⟩,⟨Z2673,(R Z7488 u116 116),Z2673,Z2673⟩,Z3895⟩,⟨⟨Z795,(R (R Z5353 u26 26) u90 90),Z795,Z795⟩,⟨(R (R Z1945 u46 46) u54 54),Z6869,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7716 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4511 u127 127)⟩⟩,⟨⟨⟨Z165,Z4873,Z165,Z165⟩,⟨(R u7 Z1141 7),(R Z5561 u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7132 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3472,(R (R (R Z7851 u44 44) u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5074 u26 26) u29 29) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5778 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,Z7295,Z2463,Z2463⟩,Z3760⟩,⟨⟨Z635,(R (R (R Z5199 u22 22) u26 26) u90 90),Z635,Z635⟩,⟨Z1817,(R Z6762 u116 116),Z1817,Z1817⟩,⟨Z2731,(R Z7578 u28 28),Z2731,Z2731⟩,(R Z4111 u14 14)⟩,⟨⟨(R u65 Z843 65),(R (R Z5370 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),(R Z6907 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),(R Z7749 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4590⟩⟩,⟨⟨⟨Z287,(R (R (R Z4920 u14 14) u84 84) u127 127),Z287,Z287⟩,⟨Z1182,Z5687,Z1182,Z1182⟩,⟨Z2226,(R (R Z7163 u44 44) u108 108),Z2226,Z2226⟩,Z3545⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z5111 u29 29) u84 84),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u65 Z1692 65),Z5798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7372,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R (R Z5234 u22 22) u29 29) u127 127),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1857,Z6803,Z1857,Z1857⟩,⟨Z2834,(R (R Z7627 u44 44) u108 108),Z2834,Z2834⟩,(R (R Z4282 u26 26) u90 90)⟩,⟨⟨(R u91 Z954 91),(R (R Z5386 u26 26) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2023 71),Z6975,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u128 (R u126 Z3302 126) 128),(R Z7767 u28 28),(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩,(R Z4647 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4750 u14 14) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),(R (R Z5406 u26 26) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2071,Z7021,Z2071,Z2071⟩,⟨Z3378,(R Z7810 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4970 u14 14) u29 29),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1372 91),Z5718,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2334,(R (R Z7223 u44 44) u108 108),Z2334,Z2334⟩,Z3668⟩,⟨⟨Z551,(R Z5157 u84 84),Z551,Z551⟩,⟨Z1749,(R Z5842 u127 127),Z1749,Z1749⟩,⟨Z2659,Z7469,Z2659,Z2659⟩,Z3862⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5329 u26 26) u29 29) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1911,(R (R Z6846 u28 28) u116 116),Z1911,Z1911⟩,⟨Z2897,(R Z7692 u28 28),Z2897,Z2897⟩,(R Z4407 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4790 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5527 u29 29),Z1105,Z1105⟩,⟨(R u57 Z2102 57),Z7061,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3428,(R (R Z7833 u44 44) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5041 u14 14) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1391 91),(R Z5752 u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2431,Z7275,Z2431,Z2431⟩,Z3718⟩,⟨⟨(R Z595 u108 108),(R Z5181 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1791,Z6725,Z1791,Z1791⟩,⟨Z2677,Z7498,Z2677,Z2677⟩,(R Z3978 u84 84)⟩,⟨⟨(R Z805 u96 96),(R (R Z5357 u26 26) u90 90),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1954,Z6875,Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z7724,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4543⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4888 u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u7 Z1148 7),(R Z5578 u29 29),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,(R (R Z7141 u44 44) u108 108),Z2171,Z2171⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1591 91),(R Z5782 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2479 u44 44) u64 64),Z7304,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3764⟩,⟨⟨Z644,(R (R (R Z5203 u22 22) u26 26) u90 90),Z644,Z644⟩,⟨Z1822,Z6779,Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z7585,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨(R u65 Z854 65),(R (R Z5374 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),Z6912,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7754 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4602⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4935 u14 14) u22 22),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1212,Z5696,Z1212,Z1212⟩,⟨Z2234,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2234,Z2234⟩,Z3613⟩,⟨⟨Z497,(R Z5132 u84 84),Z497,Z497⟩,⟨(R u65 Z1703 65),Z5804,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R Z7390 u116 116),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,Z3825⟩,⟨⟨(R u7 Z707 7),(R Z5256 u22 22),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6809,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2854,Z7631,Z2854,Z2854⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z5390 u26 26) u90 90),Z971,Z971⟩,⟨Z2041,(R Z6982 u28 28),Z2041,Z2041⟩,⟨Z3321,Z7777,Z3321,Z3321⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4759 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5410 u26 26) u90 90),Z1054,Z1054⟩,⟨Z2075,Z7026,Z2075,Z2075⟩,⟨Z3385,(R Z7815 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4977 u14 14) u29 29),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1376 91),Z5723,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7246 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3675⟩,⟨⟨Z573,(R Z5163 u84 84),Z573,Z573⟩,⟨(R Z1760 u66 66),Z5855,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R Z2663 u113 113) u116 116),(R (R Z7475 u44 44) u108 108),(R (R Z2663 u113 113) u116 116),(R (R Z2663 u113 113) u116 116)⟩,Z3868⟩,⟨⟨Z754,(R (R (R Z5333 u26 26) u29 29) u90 90),Z754,Z754⟩,⟨(R Z1921 u69 69),(R Z6854 u116 116),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7696 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4794 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5532 u29 29),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z7078 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3439,(R Z7840 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z386,(R Z5054 u14 14),Z386,Z386⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5756,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2440,(R Z7281 u116 116),Z2440,Z2440⟩,Z3735⟩,⟨⟨Z599,(R (R Z5186 u84 84) u127 127),Z599,Z599⟩,⟨Z1796,Z6735,Z1796,Z1796⟩,⟨Z2681,(R Z7520 u116 116),Z2681,Z2681⟩,Z4014⟩,⟨⟨(R Z810 u96 96),(R (R Z5361 u26 26) u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1972 u110 110),(R (R Z6880 u44 44) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3020 57),(R (R Z7729 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5661,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7150 u116 116),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3512⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R (R (R Z5084 u26 26) u84 84) u90 90),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u32 Z1614 32),(R Z5787 u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u128 Z2490 128),(R Z7343 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3780⟩,⟨⟨(R Z650 u69 69),(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1830,Z6786,Z1830,Z1830⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z7595 u28 28) u116 116),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R (R Z4258 u26 26) u29 29) u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5378 u26 26) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2010 71),Z6926,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 Z3104 128),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u128 Z3104 128),(R u128 Z3104 128)⟩,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R (R Z4942 u14 14) u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1231 u84 84),(R Z5701 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2239 u108 108),(R Z7178 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3619⟩,⟨⟨(R Z518 u27 27),(R Z5138 u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1723,Z5812,Z1723,Z1723⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7400,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3829⟩,⟨⟨(R u7 Z716 7),(R Z5277 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R Z6816 u116 116),Z1879,Z1879⟩,⟨Z2863,(R (R Z7650 u28 28) u116 116),Z2863,Z2863⟩,(R (R Z4298 u26 26) u90 90)⟩,⟨⟨Z977,(R (R Z5394 u26 26) u90 90),Z977,Z977⟩,⟨Z2047,Z6991,Z2047,Z2047⟩,⟨Z3335,(R (R Z7787 u44 44) u108 108),Z3335,Z3335⟩,Z4683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4726 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z989,(R (R Z5399 u26 26) u90 90),Z989,Z989⟩,⟨Z2059,(R Z6998 u28 28),Z2059,Z2059⟩,⟨Z3353,Z7797,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4947 u14 14) u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5706 u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2310,(R Z7192 u28 28),Z2310,Z2310⟩,Z3645⟩,⟨⟨(R u91 Z529 91),(R (R Z5147 u84 84) u127 127),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1734,Z5823,Z1734,Z1734⟩,⟨Z2632,(R Z7442 u116 116),Z2632,Z2632⟩,Z3835⟩,⟨⟨(R u7 Z725 7),(R Z5292 u22 22),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,Z6836,Z1899,Z1899⟩,⟨(R Z2875 u127 127),Z7675,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4768 u22 22) u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,(R (R Z5415 u26 26) u90 90),Z1067,Z1067⟩,⟨Z2081,(R (R Z7033 u44 44) u108 108),Z2081,Z2081⟩,⟨Z3413,Z7824,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z344 7),(R Z5013 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1384 91),Z5736,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2402,(R (R Z7261 u44 44) u108 108),Z2402,Z2402⟩,Z3696⟩,⟨⟨Z580,(R (R Z5171 u84 84) u127 127),Z580,Z580⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨Z2670,(R (R Z7483 u44 44) u108 108),Z2670,Z2670⟩,Z3883⟩,⟨⟨Z785,(R (R (R Z5338 u26 26) u29 29) u90 90),Z785,Z785⟩,⟨Z1928,(R Z6861 u116 116),Z1928,Z1928⟩,⟨(R (R Z2927 u116 116) u118 118),Z7713,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,Z4502⟩⟩,⟨⟨⟨Z162,Z4843,Z162,Z162⟩,⟨(R u7 Z1132 7),(R Z5552 u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),(R Z7105 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3447,(R Z7848 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5067 u22 22) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5769,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2452 u127 127),(R (R (R Z7288 u44 44) u108 108) u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3756⟩,⟨⟨Z629,(R (R (R Z5196 u22 22) u26 26) u90 90),Z629,Z629⟩,⟨Z1813,Z6752,Z1813,Z1813⟩,⟨Z2686,(R (R Z7561 u44 44) u108 108),Z2686,Z2686⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R u1 Z825 1),(R (R Z5366 u26 26) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1981 7),(R (R Z6897 u44 44) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4585 u127 127)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R (R Z4917 u14 14) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1172 71),Z5680,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2210 u44 44),Z7157,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3522⟩,⟨⟨Z479,(R (R Z5106 u29 29) u84 84),Z479,Z479⟩,⟨(R u1 Z1666 1),Z5794,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7365,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨Z689,(R (R Z5228 u22 22) u29 29),Z689,Z689⟩,⟨Z1845,Z6795,Z1845,Z1845⟩,⟨Z2827,Z7615,Z2827,Z2827⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R Z938 u27 27),(R (R Z5383 u26 26) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2019 71),(R Z6944 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4735 u14 14) u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5403 u26 26) u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2068,Z7016,Z2068,Z2068⟩,⟨Z3373,(R Z7806 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),Z5714,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7199,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z546,(R Z5152 u84 84),Z546,Z546⟩,⟨Z1743,(R Z5837 u127 127),Z1743,Z1743⟩,⟨Z2656,(R (R Z7457 u44 44) u108 108),Z2656,Z2656⟩,Z3859⟩,⟨⟨(R u71 Z740 71),(R Z5305 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1905,(R Z6843 u28 28),Z1905,Z1905⟩,⟨Z2884,(R Z7685 u116 116),Z2884,Z2884⟩,(R Z4383 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4787 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1074 u69 69),(R Z5523 u29 29),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2089 57),Z7048,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,(R Z7830 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z5035 u14 14) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1388 91),(R Z5746 u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2423,Z7267,Z2423,Z2423⟩,Z3712⟩,⟨⟨Z589,(R Z5178 u84 84),Z589,Z589⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨Z2674,Z7490,Z2674,Z2674⟩,Z3939⟩,⟨⟨Z797,(R (R Z5354 u26 26) u90 90),Z797,Z797⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6870 u44 44) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7718,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4523⟩⟩,⟨⟨⟨Z185,(R Z4875 u127 127),Z185,Z185⟩,⟨(R u7 Z1143 7),(R Z5564 u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z7133 u28 28) u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3498,(R Z7852 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1499 u125 125),Z5779,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7298,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3761⟩,⟨⟨Z637,(R (R (R Z5200 u22 22) u26 26) u90 90),Z637,Z637⟩,⟨Z1818,Z6771,Z1818,Z1818⟩,⟨Z2735,Z7579,Z2735,Z2735⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5371 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6909,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,Z4594⟩⟩,⟨⟨⟨Z288,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90),Z288,Z288⟩,⟨(R u32 Z1200 32),Z5691,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2228,Z7164,Z2228,Z2228⟩,Z3546⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z5114 u29 29) u84 84) u127 127),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7375 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5249 u22 22),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6804 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2836,(R (R (R Z7628 u44 44) u108 108) u116 116),Z2836,Z2836⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R u91 Z958 91),(R (R Z5387 u26 26) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2024,Z6976,Z2024,Z2024⟩,⟨(R u128 (R u126 Z3304 126) 128),(R (R Z7768 u28 28) u116 116),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4751 u22 22) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1050,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1050,Z1050⟩,⟨Z2072,(R (R Z7023 u44 44) u108 108),Z2072,Z2072⟩,⟨Z3380,(R (R Z7812 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4971 u14 14) u29 29),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1373 91),Z5719,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2336,(R Z7236 u116 116),Z2336,Z2336⟩,Z3670⟩,⟨⟨Z557,(R Z5158 u84 84),Z557,Z557⟩,⟨Z1750,(R Z5846 u127 127),Z1750,Z1750⟩,⟨(R (R Z2660 u113 113) u116 116),(R (R Z7470 u44 44) u108 108),(R (R Z2660 u113 113) u116 116),(R (R Z2660 u113 113) u116 116)⟩,Z3863⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5330 u26 26) u29 29) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1914,Z6849,Z1914,Z1914⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R Z4411 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4791 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5528 u29 29),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z7071,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3430,(R Z7835 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),(R Z5042 u14 14),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1392 91),Z5753,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2432,(R Z7276 u116 116),Z2432,Z2432⟩,Z3719⟩,⟨⟨(R Z596 u108 108),(R (R Z5182 u84 84) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1792,Z6726,Z1792,Z1792⟩,⟨Z2678,(R Z7499 u116 116),Z2678,Z2678⟩,(R (R Z3986 u26 26) u90 90)⟩,⟨⟨(R Z807 u96 96),(R (R Z5358 u26 26) u90 90),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1957,(R Z6876 u116 116),Z1957,Z1957⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R Z7725 u116 116),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4889,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5579 u29 29),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7143 u116 116),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5783,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7338,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R Z646 u69 69),(R (R (R Z5204 u22 22) u26 26) u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1824,Z6780,Z1824,Z1824⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7586 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4190 u22 22) u26 26) u90 90)⟩,⟨⟨(R Z859 u113 113),(R (R Z5375 u26 26) u90 90),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u7 Z1996 7),(R (R Z6913 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7755 u28 28) u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4607⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R (R Z4938 u14 14) u26 26) u29 29) u90 90),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1224,Z5698,Z1224,Z1224⟩,⟨(R Z2236 u108 108),(R Z7170 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3615⟩,⟨⟨(R Z514 u27 27),(R Z5133 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1706 u113 113),(R Z5806 u127 127),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z7391,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,Z3826⟩,⟨⟨(R u7 Z710 7),(R (R Z5257 u22 22) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1869 u108 108) u116 116),Z6813,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2855,Z7642,Z2855,Z2855⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z973,(R (R Z5391 u26 26) u90 90),Z973,Z973⟩,⟨Z2042,Z6985,Z2042,Z2042⟩,⟨Z3322,(R (R Z7778 u44 44) u108 108),Z3322,Z3322⟩,(R Z4670 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4760 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1056,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1056,Z1056⟩,⟨Z2077,(R (R Z7027 u44 44) u108 108),Z2077,Z2077⟩,⟨Z3386,(R (R Z7819 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4995 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1377 91),Z5730,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7247,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3677⟩,⟨⟨Z574,(R (R Z5164 u84 84) u127 127),Z574,Z574⟩,⟨(R Z1761 u66 66),(R Z5856 u127 127),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2665 u113 113),(R Z7477 u116 116),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3875⟩,⟨⟨Z758,(R (R (R Z5334 u26 26) u29 29) u90 90),Z758,Z758⟩,⟨(R Z1922 u69 69),Z6857,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u128 Z2912 128),(R (R Z7701 u44 44) u108 108),(R u128 Z2912 128),(R u128 Z2912 128)⟩,Z4482⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4795 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5539 u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2121 121),(R Z7080 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3441,(R (R Z7843 u44 44) u108 108),Z3441,Z3441⟩⟩,⟨⟨Z387,(R (R Z5056 u14 14) u127 127),Z387,Z387⟩,⟨Z1484,Z5757,Z1484,Z1484⟩,⟨(R Z2448 u127 127),(R (R Z7283 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3737⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5188 u84 84),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1797,Z6737,Z1797,Z1797⟩,⟨Z2682,(R (R (R Z7527 u28 28) u44 44) u108 108),Z2682,Z2682⟩,Z4030⟩,⟨⟨Z811,(R (R (R Z5362 u26 26) u90 90) u127 127),Z811,Z811⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z6881 u116 116),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z3021 57),(R Z7732 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4567⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4912 u14 14) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5667,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7152,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3515⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5788 u127 127),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u128 Z2500 128),Z7348,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3782⟩,⟨⟨(R Z651 u69 69),(R (R Z5223 u22 22) u29 29),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1831,Z6788,Z1831,Z1831⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7596 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R (R Z4259 u26 26) u29 29) u90 90)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5379 u26 26) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u71 Z2012 71),Z6933,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z7760 u28 28),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z4943 u14 14) u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5702,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R Z2240 u108 108),Z7179,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3620⟩,⟨⟨(R Z519 u27 27),(R Z5139 u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1724,(R Z5816 u127 127),Z1724,Z1724⟩,⟨Z2613,(R Z7409 u116 116),Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u7 Z719 7),(R Z5285 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1885,(R (R Z6825 u44 44) u108 108),Z1885,Z1885⟩,⟨Z2864,(R (R Z7663 u44 44) u108 108),Z2864,Z2864⟩,(R (R Z4299 u26 26) u90 90)⟩,⟨⟨Z980,(R (R Z5395 u26 26) u90 90),Z980,Z980⟩,⟨Z2053,(R Z6993 u28 28),Z2053,Z2053⟩,⟨Z3337,(R Z7789 u116 116),Z3337,Z3337⟩,(R Z4691 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4727 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z992 u28 28),(R (R Z5400 u26 26) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2061,(R (R Z6999 u28 28) u116 116),Z2061,Z2061⟩,⟨Z3355,(R (R Z7799 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4948 u14 14) u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5707 u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7193,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3647⟩,⟨⟨(R u91 Z535 91),(R Z5148 u84 84),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1739,(R Z5827 u127 127),Z1739,Z1739⟩,⟨Z2633,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2633,Z2633⟩,Z3837⟩,⟨⟨(R u71 Z733 71),(R Z5296 u22 22),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1900,(R Z6837 u116 116),Z1900,Z1900⟩,⟨(R Z2876 u127 127),(R Z7676 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4310 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4781 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u69 69),(R (R (R Z5416 u26 26) u90 90) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2082,(R Z7034 u116 116),Z2082,Z2082⟩,⟨Z3415,Z7826,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z361 71),(R Z5021 u14 14),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1385 91),Z5740,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,Z7262,Z2404,Z2404⟩,Z3707⟩,⟨⟨Z583,(R Z5172 u84 84),Z583,Z583⟩,⟨Z1770,(R Z5868 u127 127),Z1770,Z1770⟩,⟨Z2671,(R (R (R Z7484 u44 44) u108 108) u116 116),Z2671,Z2671⟩,Z3884⟩,⟨⟨Z788,(R (R (R (R Z5339 u26 26) u29 29) u90 90) u127 127),Z788,Z788⟩,⟨Z1931,(R (R Z6865 u44 44) u108 108),Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z7714 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4506⟩⟩,⟨⟨⟨Z163,Z4868,Z163,Z163⟩,⟨(R u7 Z1135 7),(R Z5553 u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,(R (R Z7124 u44 44) u108 108),Z2131,Z2131⟩,⟨Z3449,(R (R (R Z7849 u44 44) u108 108) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5068 u22 22) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5775,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2453 u127 127),(R (R Z7289 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3758⟩,⟨⟨Z631,(R (R (R Z5197 u22 22) u26 26) u90 90),Z631,Z631⟩,⟨Z1814,Z6759,Z1814,Z1814⟩,⟨Z2687,(R (R Z7563 u44 44) u108 108),Z2687,Z2687⟩,(R Z4083 u14 14)⟩,⟨⟨(R u1 Z827 1),(R (R Z5367 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1984 7),Z6904,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z7745 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4918 u14 14) u84 84),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u71 Z1174 71),Z5685,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2212 u44 44),Z7158,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3524⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R Z5109 u29 29) u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u1 Z1672 1),Z5796,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R (R Z7366 u44 44) u108 108),Z2560,Z2560⟩,Z3803⟩,⟨⟨(R Z699 u94 94),(R (R Z5230 u22 22) u29 29),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1848,(R Z6796 u28 28),Z1848,Z1848⟩,⟨Z2830,(R (R Z7623 u44 44) u108 108),Z2830,Z2830⟩,(R (R Z4278 u26 26) u90 90)⟩,⟨⟨Z940,(R (R Z5384 u26 26) u90 90),Z940,Z940⟩,⟨(R u71 Z2021 71),Z6960,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7765 u28 28) u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4739 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1046 u22 22),(R (R Z5404 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2069,(R (R Z7018 u44 44) u108 108),Z2069,Z2069⟩,⟨Z3375,(R (R Z7808 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4967 u14 14) u29 29),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u91 Z1369 91),Z5715,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2321 u61 61),(R Z7200 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3663⟩,⟨⟨Z547,(R Z5153 u84 84),Z547,Z547⟩,⟨Z1744,Z5838,Z1744,Z1744⟩,⟨Z2657,(R Z7459 u116 116),Z2657,Z2657⟩,Z3860⟩,⟨⟨(R u71 Z742 71),(R (R Z5312 u22 22) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1908,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1908,Z1908⟩,⟨Z2885,(R Z7690 u28 28),Z2885,Z2885⟩,(R Z4391 u29 29)⟩⟩,⟨⟨⟨Z88,(R (R Z4788 u26 26) u90 90),Z88,Z88⟩,⟨(R Z1075 u69 69),(R Z5524 u29 29),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u57 Z2095 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7831,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R Z5039 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1389 91),(R Z5749 u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2428,(R Z7270 u116 116),Z2428,Z2428⟩,Z3713⟩,⟨⟨Z593,(R Z5179 u84 84),Z593,Z593⟩,⟨Z1788,Z6720,Z1788,Z1788⟩,⟨Z2675,(R Z7491 u28 28),Z2675,Z2675⟩,Z3967⟩,⟨⟨Z799,(R (R Z5355 u26 26) u90 90),Z799,Z799⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6872 u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R (R Z7719 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4527⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4876,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨(R u7 Z1145 7),(R Z5570 u29 29),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7134 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3500⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5780,Z1553,Z1553⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7302,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z638,(R (R (R Z5201 u22 22) u26 26) u90 90),Z638,Z638⟩,⟨Z1819,Z6774,Z1819,Z1819⟩,⟨(R (R Z2740 u54 54) u61 61),Z7583,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),Z6910,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R (R Z7752 u28 28) u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩,Z4595⟩⟩,⟨⟨⟨Z289,(R (R (R Z4923 u14 14) u22 22) u29 29),Z289,Z289⟩,⟨Z1201,Z5693,Z1201,Z1201⟩,⟨Z2230,(R Z7165 u116 116),Z2230,Z2230⟩,Z3547⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R Z5127 u84 84),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7383,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5251 u22 22),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1866 u108 108),Z6807,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2848,(R (R Z7629 u44 44) u108 108),Z2848,Z2848⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u91 Z961 91),(R (R Z5388 u26 26) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2030,Z6977,Z2030,Z2030⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),(R (R Z7772 u44 44) u108 108),(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,Z4659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1051,(R (R Z5408 u26 26) u90 90),Z1051,Z1051⟩,⟨Z2073,Z7024,Z2073,Z2073⟩,⟨Z3382,(R (R (R Z7813 u44 44) u108 108) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4973 u14 14) u29 29),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1374 91),Z5721,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2339,(R Z7238 u28 28),Z2339,Z2339⟩,Z3671⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5159 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1752,(R Z5852 u127 127),Z1752,Z1752⟩,⟨(R (R Z2661 u113 113) u116 116),(R Z7472 u116 116),(R (R Z2661 u113 113) u116 116),(R (R Z2661 u113 113) u116 116)⟩,Z3864⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5331 u26 26) u29 29) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1919 u69 69),Z6851,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7694 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4471⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4792 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R Z5529 u29 29),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R Z7072 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3434,(R (R Z7837 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5046 u14 14) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1393 91),Z5754,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2434,Z7278,Z2434,Z2434⟩,Z3722⟩,⟨⟨(R Z597 u108 108),(R Z5184 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1793,(R (R Z6727 u44 44) u108 108),Z1793,Z1793⟩,⟨Z2679,(R Z7512 u28 28),Z2679,Z2679⟩,Z4006⟩,⟨⟨(R Z808 u96 96),(R (R Z5359 u26 26) u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1963,(R (R Z6878 u44 44) u108 108),Z1963,Z1963⟩,⟨Z3018,(R (R Z7727 u44 44) u108 108),Z3018,Z3018⟩,Z4555⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4891,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1158 71),(R Z5582 u29 29),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7146,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3506⟩,⟨⟨Z436,(R (R (R Z5082 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5784,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R u128 Z2488 128),Z7340,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3776⟩,⟨⟨(R Z647 u69 69),(R (R (R Z5205 u22 22) u26 26) u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1825,Z6781,Z1825,Z1825⟩,⟨Z2761,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2761,Z2761⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨Z864,(R (R Z5376 u26 26) u90 90),Z864,Z864⟩,⟨(R u7 Z1997 7),(R Z6915 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7756 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4611⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R (R Z4940 u14 14) u26 26) u90 90),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5699,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2237 u108 108),(R Z7172 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3616⟩,⟨⟨Z515,(R Z5135 u84 84),Z515,Z515⟩,⟨Z1712,Z5809,Z1712,Z1712⟩,⟨(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R (R Z2610 u113 113) u116 116) u122 122),(R (R (R Z2610 u113 113) u116 116) u122 122)⟩,Z3827⟩,⟨⟨(R u7 Z713 7),(R Z5269 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z6814 u44 44) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2857,(R (R (R Z7648 u28 28) u44 44) u108 108),Z2857,Z2857⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z974,(R (R Z5392 u26 26) u90 90),Z974,Z974⟩,⟨Z2044,(R (R Z6988 u44 44) u108 108),Z2044,Z2044⟩,⟨Z3323,(R Z7780 u116 116),Z3323,Z3323⟩,(R Z4671 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4762 u84 84),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1058,(R (R Z5412 u26 26) u90 90),Z1058,Z1058⟩,⟨Z2078,Z7030,Z2078,Z2078⟩,⟨Z3388,(R Z7821 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),(R Z5008 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1378 91),(R Z5731 u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3689⟩,⟨⟨Z575,(R Z5166 u84 84),Z575,Z575⟩,⟨(R Z1762 u66 66),Z5860,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2667,(R (R Z7479 u44 44) u108 108),Z2667,Z2667⟩,Z3880⟩,⟨⟨Z776,(R (R (R Z5335 u26 26) u29 29) u90 90),Z776,Z776⟩,⟨(R Z1923 u69 69),Z6858,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u128 Z2913 128),(R Z7703 u116 116),(R u128 Z2913 128),(R u128 Z2913 128)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4796 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5540 u29 29),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2123 121),Z7096,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3443,(R (R (R Z7844 u44 44) u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,Z5759,Z1485,Z1485⟩,⟨Z2449,Z7284,Z2449,Z2449⟩,Z3738⟩,⟨⟨(R Z625 u29 29),(R Z5190 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1799,Z6743,Z1799,Z1799⟩,⟨Z2683,(R (R Z7529 u28 28) u116 116),Z2683,Z2683⟩,Z4042⟩,⟨⟨(R u1 Z814 1),(R (R Z5363 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6893,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z3029 57),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4914 u14 14) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5670,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z7153,Z2189,Z2189⟩,Z3517⟩,⟨⟨Z467,(R (R (R Z5086 u26 26) u84 84) u90 90),Z467,Z467⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5789,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7349 u44 44) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3787⟩,⟨⟨Z679,(R (R Z5224 u22 22) u29 29),Z679,Z679⟩,⟨Z1834,(R (R Z6789 u44 44) u108 108),Z1834,Z1834⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z7601 u44 44) u108 108),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5380 u26 26) u90 90),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u71 Z2013 71),Z6934,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3231,(R (R Z7761 u28 28) u116 116),Z3231,Z3231⟩,Z4623⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z4944 u14 14) u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u96 96),Z5703,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2241,(R (R Z7184 u44 44) u108 108),Z2241,Z2241⟩,Z3635⟩,⟨⟨(R u91 Z522 91),(R Z5141 u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1726,Z5817,Z1726,Z1726⟩,⟨Z2619,Z7412,Z2619,Z2619⟩,Z3831⟩,⟨⟨(R u7 Z720 7),(R Z5288 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z6830,Z1893,Z1893⟩,⟨(R Z2872 u127 127),(R (R Z7669 u44 44) u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨Z982,(R (R (R Z5396 u26 26) u90 90) u127 127),Z982,Z982⟩,⟨Z2055,(R Z6995 u28 28),Z2055,Z2055⟩,⟨Z3341,(R (R Z7791 u44 44) u108 108),Z3341,Z3341⟩,Z4702⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31964 ok31964)
