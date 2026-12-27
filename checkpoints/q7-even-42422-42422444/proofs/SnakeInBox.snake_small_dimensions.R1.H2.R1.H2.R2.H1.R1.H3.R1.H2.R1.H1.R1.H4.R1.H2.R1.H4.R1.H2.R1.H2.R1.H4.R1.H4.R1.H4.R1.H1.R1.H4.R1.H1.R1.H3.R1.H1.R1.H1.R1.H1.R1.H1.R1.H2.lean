import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s31264 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105561572507659) (lf 90117) (lf 90117)) (node (lf 10994736881380117200906) (lf 918834387058524214) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1495239061920104460) (lf 1103489670241091596) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 101160975794198) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 10201415738) (lf 42334217805837) (lf 42334217805837)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1103473179177041956) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 936849883469054008) (lf 3178761) (lf 3178761))) (node (node (lf 7822122132367603810436) (lf 9150449837458353291292) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414162721943142426) (lf 1026930674659786824) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690034775) (lf 1130525564609478712) (lf 53332690034775) (lf 53332690034775)) (lf 3473717)) (node (node (lf 11476967587) (lf 819754095744565300) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1035951068054077536) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892519) (lf 7010429357724455305228) (lf 1892519) (lf 1892519)) (lf 3359083))) (node (node (node (lf 1597579) (lf 123154631475296) (lf 1597579) (lf 1597579)) (node (lf 103915460059301) (lf 1026920779055136822) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898083468) (lf 1130500273425743892) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 747682206444732442) (lf 8523800631) (lf 8523800631))) (node (node (lf 18120032266) (lf 954875281389813836) (lf 18120032266) (lf 18120032266)) (node (lf 31339772698647) (lf 8265123235300205346880) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 1103478676869480486) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293455)) (node (node (lf 1269787) (lf 1026906484464451612) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 1117004865827897420) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708973774) (lf 138002265997386) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3350935)) (node (node (lf 15369281699) (lf 900818889976905780) (lf 15369281699) (lf 15369281699)) (node (lf 15503909065) (lf 126452293828710) (lf 15503909065) (lf 15503909065)) (node (lf 61030076604459) (lf 765688905285763084) (lf 61030076604459) (lf 61030076604459)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1008892088639291420) (lf 9463472261) (lf 9463472261)) (node (lf 16040452267) (lf 1035933474257109050) (lf 16040452267) (lf 16040452267)) (node (lf 1958095) (lf 138001057775638) (lf 1958095) (lf 1958095)) (node (lf 2056381) (lf 792723700276658212) (lf 2056381) (lf 2056381))) (node (node (lf 14026940553) (lf 119856969007194) (lf 14026940553) (lf 14026940553)) (node (lf 1107989974220161190) (lf 1035933474525855808) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769429) (lf 1103483075184492586) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 18143888236565) (lf 94566456180780) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421881) (lf 1035944470984310868) (lf 106115691421881) (lf 106115691421881)) (node (lf 15101313244) (lf 738665108095549448) (lf 15101313244) (lf 15101313244)) (lf 3293521)) (node (node (lf 1324114369164140578) (lf 1035926877858742324) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14027399365) (lf 1103473177297993736) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833871) (lf 8781505939988143390732) (lf 61030076833871) (lf 61030076833871)) (lf 85771236130844))) (node (node (node (lf 10268778629) (lf 98966247964724) (lf 10268778629) (lf 10268778629)) (node (lf 11879686289) (lf 119854284357690) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556937) (lf 1130517866014703642) (lf 123709085556937) (lf 123709085556937)) (node (lf 991345) (lf 936839987864404006) (lf 991345) (lf 991345))) (node (node (lf 46732801187861) (lf 774704901707366428) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297241) (lf 8265096218100487585864) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956933029675210) (lf 1130514568956166192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309863)) (node (node (lf 12819095707) (lf 981879285223211052) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 1117010363386036310) (lf 1728707) (lf 1728707)) (node (lf 195719848542276) (lf 828737104132898824) (lf 195719848542276) (lf 195719848542276)) (lf 3440987)) (node (node (lf 12416589989) (lf 1116992771199549494) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 1130525561388253192) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 6789167512429386874900) (lf 974899) (lf 974899)) (lf 100064887177270)))) (node (node (node (node (lf 155659) (lf 116557561593940) (lf 155659) (lf 155659)) (node (lf 95669055742090) (lf 9150539923744552026166) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793849541) (lf 134699570364428) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056518695862450) (lf 1071964470836232214) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887797121271134789642) (lf 981890282084319296) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1387139475112869924) (lf 7822338327135587500096) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569923) (lf 1103483074781839396) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 936853182003937342) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957885309060) (lf 900805695837372444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058221) (lf 109958679838792) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1130514569895690302) (lf 69825364451415) (lf 69825364451415)) (lf 3178809)) (node (node (lf 12013854883) (lf 7527136372163099492404) (lf 12013854883) (lf 12013854883)) (node (lf 117111478853765) (lf 1035953265735155812) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 666609716570521612) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 873787397950750852) (lf 9329049706) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6936768500368374268044) (lf 100063075188790) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 7010528444612839030810) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695889) (lf 116558434009172) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 981890279399964736) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775720983) (lf 1130507971215212582) (lf 52232775720983) (lf 52232775720983)) (lf 3227925)) (node (node (lf 50031738707987) (lf 85770363600924) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550622) (lf 963886876006727764) (lf 105565935550622) (lf 105565935550622)) (node (lf 1008928926440472734) (lf 1130525566220091472) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3342661)) (node (node (lf 15369347237) (lf 954862084565925940) (lf 15369347237) (lf 15369347237)) (node (lf 126457663258818) (lf 136347898544234) (lf 126457663258818) (lf 126457663258818)) (node (lf 15906676941) (lf 738667310608580620) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1116978479696379932) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 105561572507706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 138003608223766) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941725) (lf 6789194543922755797030) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 123155503890528) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 105560633327680) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987498068) (lf 1130514568553513002) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3211553)) (node (node (lf 1279039888305635348) (lf 9150449846254446313516) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 869299194305118384) (lf 116556689178708) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1859683) (lf 6272586614173472079880) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 15503646887) (lf 98964503085108) (lf 15503646887) (lf 15503646887)) (node (lf 14027399305) (lf 1103478674856214536) (lf 14027399305) (lf 14027399305)) (node (lf 13503584177088541573198) (lf 6789095454835348815892) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 94567328989228))) (node (node (node (lf 13490135177) (lf 954863186761908278) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 123153758814266) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 137999715434528) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 925761) (lf 828755795830571050) (lf 925761) (lf 925761))) (node (node (lf 117108257235091) (lf 8043600157037493141532) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 8043744296414825070664) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 1130525564072607792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260715)) (node (node (lf 53330676293661) (lf 1035922479409578028) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530236715075) (lf 9150593986731289870426) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789637) (lf 909801897425715208) (lf 15369789637) (lf 15369789637)) (lf 3211615)) (node (node (lf 1515685) (lf 7822284278442500816950) (lf 1515685) (lf 1515685)) (node (lf 99740291233317385788735498) (lf 1130484879725854732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 7674674278363839266836) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 105557411708939)))) (node (node (node (node (lf 548899) (lf 117657073336406) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 963870384271835190) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 1130488178797658132) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007221) (lf 738675003700281370) (lf 2007221) (lf 2007221))) (node (node (lf 95118293049477) (lf 918844285347528776) (lf 95118293049477) (lf 95118293049477)) (node (lf 99517816152213) (lf 8043735284817523802176) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531272257522516036) (lf 1130514568150859812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 8781587038866296668234) (lf 3244301) (lf 3244301))) (node (node (lf 152837888065559) (lf 8265105201110486532124) (lf 152837888065559) (lf 152837888065559)) (node (lf 1564735) (lf 1117002667207360584) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 1130534361105285182) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3391803)) (node (node (lf 8338730055520019054755) (lf 864790091615698996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167502018) (lf 125352782151780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 738667307118805004) (lf 1892581) (lf 1892581)) (lf 3391859))) (node (node (node (lf 2483101701) (lf 136348770959472) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 100064014762038) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448523) (lf 137999044263958) (lf 14027448523) (lf 14027448523)) (node (lf 16577650871) (lf 828746999737548826) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433759) (lf 1008923974476496982) (lf 1433759) (lf 1433759)) (node (lf 135802102669479) (lf 8486511185782886891584) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145746) (lf 1103496269055787046) (lf 135254830145746) (lf 135254830145746)) (lf 3277079)) (node (node (lf 10404369013426299748362) (lf 7084369473998944649260) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1581121) (lf 1008922872280514644) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 138004682096728) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 99517413499013) (lf 963869284760207412) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1103463281693196296) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 7674611223571009454092) (lf 1957999) (lf 1957999)) (lf 10201686074))) (node (node (node (lf 13221666949) (lf 954857689203769388) (lf 13221666949) (lf 13221666949)) (node (lf 167133284016172) (lf 112157300195386) (lf 167133284016172) (lf 167133284016172)) (node (lf 62128917192781) (lf 1130494776270176282) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735135) (lf 7674674288259443916838) (lf 8523735135) (lf 8523735135))) (node (node (lf 5570256915) (lf 125354527146084) (lf 5570256915) (lf 5570256915)) (node (lf 1405189058732695606) (lf 105561572900928) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 52232909905947) (lf 1130525563669954602) (lf 52232909905947) (lf 52232909905947)) (lf 3326241)) (node (node (lf 103914386137229) (lf 900814490990870572) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115490054320) (lf 1008923971792142422) (lf 106115490054320) (lf 106115490054320)) (node (lf 7181492323) (lf 693629115311538184) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 11208532105) (lf 864791188308705334) (lf 11208532105) (lf 11208532105)) (node (lf 13490495625) (lf 1103486371437723656) (lf 13490495625) (lf 13490495625)) (node (lf 131407076245678) (lf 765693303332274196) (lf 131407076245678) (lf 131407076245678)) (lf 98965375549492))) (node (node (node (lf 221195) (lf 100065759543350) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 7517061178) (lf 3959873587) (lf 3959873587)) (node (lf 1008921229187940496) (lf 138000520839200) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3195139) (lf 8781505959779352690736) (lf 3195139) (lf 3195139))) (node (node (lf 117108525703317) (lf 864776894657544220) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711688377) (lf 963880279876485192) (lf 16711688377) (lf 16711688377)) (node (lf 14832853149) (lf 1130507972423172152) (lf 14832853149) (lf 14832853149)) (lf 3178801)) (node (node (lf 158336117375009) (lf 94566456573996) (lf 158336117375009) (lf 158336117375009)) (node (lf 55530236715013) (lf 119855224012890) (lf 55530236715013) (lf 55530236715013)) (node (lf 1892455) (lf 666609712141336588) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 1450121) (lf 8486367065097252634678) (lf 1450121) (lf 1450121)) (node (lf 927853687049044106) (lf 1130493675819008012) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007251) (lf 7674755343157132083220) (lf 2007251) (lf 2007251)) (lf 9329000506)))) (node (node (node (node (lf 1335429) (lf 1117012563684425818) (lf 1335429) (lf 1335429)) (node (lf 1351106279510458404) (lf 9150593966940080570422) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8117504253868195217548) (lf 1103473178103300116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8121147479) (lf 738675007189975066) (lf 8121147479) (lf 8121147479))) (node (node (lf 7526974222789667537028) (lf 1026930676404617288) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424645268) (lf 954868682575216704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1130525563267301412) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 12349284500) (lf 981870489130188828) (lf 12349284500) (lf 12349284500)) (node (lf 69823216705591) (lf 981896877409255500) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 1130525565414785092) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)) (node (node (lf 55528894275589) (lf 7822320306140008218676) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 126451354255462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040037) (lf 6272586616372495335436) (lf 2040037) (lf 2040037)) (lf 3539315))) (node (node (node (lf 4630618117) (lf 136348771008632) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 963875879145439290) (lf 12819243183) (lf 12819243183)) (node (lf 1695947) (lf 138000118136854) (lf 1695947) (lf 1695947)) (node (lf 136905708437688) (lf 828753594659684384) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 117657945751638) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925158) (lf 1008911878103760960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348809) (lf 1130525563401519142) (lf 53332287348809) (lf 53332287348809)) (lf 3195163)) (node (node (lf 981871590655615114) (lf 819749698637578284) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4362592305) (lf 1026937271729553492) (lf 4362592305) (lf 4362592305)) (node (lf 53332287299617) (lf 5682263782215928414216) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 1368103) (lf 1008905281033994292) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1130488177992351752) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 7453313345080875483148) (lf 69826572574823) (lf 69826572574823)) (lf 819740903416971292))) (node (node (node (lf 17716813828) (lf 900818891721736244) (lf 17716813828) (lf 17716813828)) (node (lf 11879702701) (lf 117656200593466) (lf 11879702701) (lf 11879702701)) (node (lf 12396716473473078771788) (lf 1130504671874973722) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1040505) (lf 8191210143922015158310) (lf 1040505) (lf 1040505))) (node (node (lf 12013756563) (lf 10201579626) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719513) (lf 918844282663174216) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610379350219) (lf 1130504673351368752) (lf 122610379350219) (lf 122610379350219)) (lf 3162407)) (node (node (lf 990895282651873428) (lf 8265096202707324796972) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13624713411) (lf 1035945569556414550) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 7674593206973476683784) (lf 15504007363) (lf 15504007363)) (lf 3277145)) (node (node (lf 1450151) (lf 1026920777309962294) (lf 1450151) (lf 1450151)) (node (lf 58829174317131) (lf 1130514566271811592) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584210993) (lf 6789140490831622602772) (lf 7584210993) (lf 7584210993)) (lf 963870385144250422))) (node (node (node (lf 1269899) (lf 116558433779770) (lf 1269899) (lf 1269899)) (node (lf 12148170899) (lf 8456634426) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 138002265882656) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 7674728341350577111096) (lf 3285391) (lf 3285391))) (node (node (lf 117108525670533) (lf 8043645193033766928412) (lf 117108525670533) (lf 117108525670533)) (node (lf 32439015923739) (lf 9150593976835685220424) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 1130517868027969592) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 2885984291) (lf 7527091336166825705524) (lf 2885984291) (lf 2885984291)) (node (lf 97926681115943860034904068) (lf 1026943867859796064) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504007335) (lf 6124985642184786214924) (lf 15504007335) (lf 15504007335)) (lf 3506533)) (node (node (lf 58827831877675) (lf 864791192469504054) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 1103478675124649996) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023635) (lf 84668301131798) (lf 2023635) (lf 2023635)) (lf 981890281211904064))))) (node (node (node (node (node (lf 155653) (lf 105562445430848) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 9150503894947532996662) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920055308) (lf 1130514566540247052) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1859795) (lf 999903577189629974) (lf 1859795) (lf 1859795))) (node (node (lf 9887652997285959254020) (lf 136349643374650) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 900825486107148352) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698602707) (lf 1130494776941264932) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 8781587028970692018232) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957885309074) (lf 864776898818342940) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953559221) (lf 1035937872572366920) (lf 12953559221) (lf 12953559221)) (node (lf 69825498701915) (lf 1103512762938409016) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 12013838499) (lf 9150404814656219037748) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1117015860944175200) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911075) (lf 7231790286609372577804) (lf 16040911075) (lf 16040911075)) (lf 3391851))) (node (node (node (lf 1335443) (lf 125353654616164) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 1035927977370370102) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1103483073708097556) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 8191102050933888303130) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 1008922874964869204) (lf 1187979) (lf 1187979)) (node (lf 65424767508503) (lf 8412697187890150195264) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1130500274633703462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326223)) (node (node (lf 32437539397651) (lf 1026906485403975708) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691372703) (lf 112158642667596) (lf 106115691372703) (lf 106115691372703)) (node (lf 8265145767599913156766) (lf 1130525565817438282) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3547567)) (node (node (lf 99517413499043) (lf 9150503893848021368884) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909059) (lf 1117019159881777254) (lf 15503909059) (lf 15503909059)) (node (lf 1630363545429098570) (lf 828739301008474124) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 1026906487148806172) (lf 10000343173) (lf 10000343173)) (node (lf 12819226791) (lf 105560230330426) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 138001460477974) (lf 16040845519) (lf 16040845519)) (node (lf 2007277) (lf 8781478931584518651940) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 1035951069798908000) (lf 14027202705) (lf 14027202705)) (node (lf 1515577) (lf 1035933474928508992) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 1130504672948715562) (lf 66526426865737) (lf 66526426865737)) (lf 3490077)) (node (node (lf 18143888236557) (lf 8043645201829859950636) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691421873) (lf 116555749605460) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709958095056) (lf 74772696449032) (lf 123709958095056) (lf 123709958095056)) (lf 3342673)) (node (node (lf 12282290339) (lf 9150620987438333214772) (lf 12282290339) (lf 12282290339)) (node (lf 1646789) (lf 1130494775062216712) (lf 1646789) (lf 1646789)) (node (lf 69826438324303) (lf 8781532961585907662860) (lf 69826438324303) (lf 69826438324303)) (lf 819749699509993516))) (node (node (node (lf 13490004101) (lf 1116991673835913268) (lf 13490004101) (lf 13490004101)) (node (lf 106114751766673) (lf 119855223881786) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085556881) (lf 137999044771866) (lf 123709085556881) (lf 123709085556881)) (node (lf 991329) (lf 792726998811541546) (lf 991329) (lf 991329))) (node (node (lf 10182836931262867980292) (lf 7084324429206577840156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526453) (lf 954873079682203720) (lf 12953526453) (lf 12953526453)) (node (lf 9224371956933029675162) (lf 1103496269726875696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162411)) (node (node (lf 14966579355) (lf 9150593961442522431532) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 117656200806486) (lf 1859779) (lf 1859779)) (node (lf 195719848542244) (lf 8781478916191355863048) (lf 195719848542244) (lf 195719848542244)) (lf 3490139)) (node (node (lf 11879620745) (lf 100064014319670) (lf 11879620745) (lf 11879620745)) (node (lf 99739700883462732043010058) (lf 1103512759717183496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 6789194534027151147028) (lf 811091) (lf 811091)) (lf 1116992772475125814)))) (node (node (node (node (lf 286731) (lf 1117009265149542484) (lf 286731) (lf 286731)) (node (lf 94569476931722) (lf 954863185017077814) (lf 94569476931722) (lf 94569476931722)) (node (lf 112713566560397) (lf 1130525561656688652) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 114355115524118) (lf 2040053) (lf 2040053))) (node (node (lf 95118293082253) (lf 105563317731392) (lf 95118293082253) (lf 95118293082253)) (node (lf 1387139475112869908) (lf 8265060184905422045248) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698569875) (lf 1130504672546062372) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 936856480538820676) (lf 3326217) (lf 3326217))) (node (node (lf 152835740327954) (lf 7896161312436369653788) (lf 152835740327954) (lf 152835740327954)) (node (lf 12685058205) (lf 109959619362888) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451407) (lf 1130517868430622782) (lf 69825364451407) (lf 69825364451407)) (lf 3277113)) (node (node (lf 15235080355) (lf 7822284277342989189172) (lf 15235080355) (lf 15235080355)) (node (lf 125908377247941) (lf 1035953266137808996) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577781927) (lf 8191020978444014092300) (lf 16577781927) (lf 16577781927)) (lf 3309935))) (node (node (node (lf 1089541) (lf 136348770959466) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1116992771199942710) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 1130517865612050452) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 8191120065332397817882) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302667) (lf 1117009266021957716) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856315822162) (lf 1103489671985922086) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3162391)) (node (node (lf 10404224881745549475850) (lf 1116978477951549468) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 105565935485086) (lf 9150548947436481200212) (lf 105565935485086) (lf 105565935485086)) (node (lf 1004422578034032798) (lf 1130534362313244752) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3457353)) (node (node (lf 12148056197) (lf 9150539922645040398388) (lf 12148056197) (lf 12148056197)) (node (lf 126458200129730) (lf 136347898544240) (lf 126458200129730) (lf 126458200129730)) (node (lf 15906676909) (lf 6789149493632830849036) (lf 15906676909) (lf 15906676909)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 85772108546076) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 109959619084346) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 138004682096662) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941693) (lf 7010591501604692099110) (lf 1941693) (lf 1941693))) (node (node (lf 1812111379) (lf 1035953268822163556) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023605) (lf 1116998268758081600) (lf 66524816023605) (lf 66524816023605)) (node (lf 12691900407449987498056) (lf 1103496269324222506) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244321)) (node (node (lf 1279038238836817932) (lf 864785694911365164) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624304824) (lf 1117009264277127252) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913040483) (lf 6493947543058389352456) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 1035927981531652258) (lf 1116991671688364084) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646729) (lf 1130500272620437512) (lf 1646729) (lf 1646729)) (node (lf 13503584177088541540430) (lf 7231817312605183361044) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 94567329038380))) (node (node (node (lf 900803498022609028) (lf 963870386016665654) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3691421747) (lf 125352782102586) (lf 3691421747) (lf 3691421747)) (node (lf 941365585509941392) (lf 137999849668640) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 794689) (lf 8781505956480817807402) (lf 794689) (lf 794689))) (node (node (lf 117108525670547) (lf 819740901202378780) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622837) (lf 8265105225299742343240) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 1103512762401538096) (lf 15101305051) (lf 15101305051)) (lf 3309867)) (node (node (lf 158333969637404) (lf 1035922479812231212) (lf 158333969637404) (lf 158333969637404)) (node (lf 46734412161093) (lf 1008926171754922074) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 936823495189987336) (lf 15906676933) (lf 15906676933)) (lf 3277151)) (node (node (lf 1351817) (lf 8043645207327418089526) (lf 1351817) (lf 1351817)) (node (lf 120410416455883) (lf 137998104707084) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 828743701202665492) (lf 2023669) (lf 2023669)) (lf 105562444922938)))) (node (node (node (node (lf 9518817198302440800260) (lf 1008926172627337306) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 26941055131661) (lf 981884781439172662) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 137998641659924) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 765696601867157530) (lf 2023543) (lf 2023543))) (node (node (lf 112711552835717) (lf 954873082366558280) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 8265096213702441074752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1531272257522515988) (lf 1103496268921569316) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 999910174259609674) (lf 3260685) (lf 3260685))) (node (node (lf 1252047979033059346) (lf 963856089681149980) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 35738356244535) (lf 954875278705459276) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668993614) (lf 1130514570298343492) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3440955)) (node (node (lf 1351717) (lf 864790092018352180) (lf 1351717) (lf 1351717)) (node (lf 7822338331541218279556) (lf 1117018059967430756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040039) (lf 765688905285681164) (lf 2040039) (lf 2040039)) (lf 3424627))) (node (node (node (lf 4630585349) (lf 8456634379) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1116992771602710582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712335) (lf 16844587030) (lf 1712335) (lf 1712335)) (node (lf 2039929) (lf 8191183115727181119514) (lf 2039929) (lf 2039929))) (node (node (lf 1695903) (lf 1035945572240769110) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 1008911876761583680) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1130517866820010022) (lf 53332287348821) (lf 53332287348821)) (lf 3293463)) (node (node (lf 120407194837147) (lf 819749697295401004) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356228145) (lf 9150593983432754987092) (lf 35738356228145) (lf 35738356228145)) (node (lf 6510338129) (lf 1130534363252768862) (lf 6510338129) (lf 6510338129)) (lf 3342667)) (node (node (lf 125906229502117) (lf 981883682330198068) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 1130484879457419272) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929895) (lf 765688908372852748) (lf 62129856929895) (lf 62129856929895)) (lf 10201686122))) (node (node (node (lf 13221798021) (lf 963864888458526764) (lf 13221798021) (lf 13221798021)) (node (lf 1369155863667154988) (lf 116555346772026) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62128917192777) (lf 1130496975293464602) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523735103) (lf 828753596807315494) (lf 8523735103) (lf 8523735103))) (node (node (lf 10403094675) (lf 126454038659174) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719541) (lf 1116998269160849472) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232909840411) (lf 1103512761998884906) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 121506572181645) (lf 9150485875051465343020) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 9150593984532266614870) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 74772696530952) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 1368229) (lf 900819985864540214) (lf 1368229) (lf 1368229)) (node (lf 14027399305) (lf 1130507969201946632) (lf 14027399305) (lf 14027399305)) (node (lf 16040706222) (lf 828743699054985236) (lf 16040706222) (lf 16040706222)) (lf 1116991672963498036))) (node (node (node (lf 352267) (lf 1116992773347541046) (lf 352267) (lf 352267)) (node (lf 3959840787) (lf 136347495776314) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 134702522892320) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 8191210153817619808312) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190661) (lf 918820090991296540) (lf 99516071190661) (lf 99516071190661)) (node (lf 136902151184537) (lf 8265123239698251857992) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305045) (lf 1103489673193881656) (lf 15101305045) (lf 15101305045)) (lf 3211569)) (node (node (lf 1297089473536073756) (lf 1116987273641852972) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55531042086981) (lf 1117012562409291866) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 5682263784414951669772) (lf 61029808365607) (lf 61029808365607)) (lf 3375461)) (node (node (lf 1515657) (lf 864791191127326774) (lf 1515657) (lf 1515657)) (node (lf 981897982156300426) (lf 1103473177566429196) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007219) (lf 738675003700232214) (lf 2007219) (lf 2007219)) (lf 9329049658)))) (node (node (node (node (lf 1597573) (lf 119856096591962) (lf 1597573) (lf 1597573)) (node (lf 1351106279510458380) (lf 1008906380545622070) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8707800064226900869260) (lf 1130494775867523092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8121147447) (lf 6272640667264605274138) (lf 8121147447) (lf 8121147447))) (node (node (lf 7527046280383705464964) (lf 109961364242504) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 1103512761596231716) (lf 121510330671253) (lf 121510330671253)) (lf 3211535)) (node (node (lf 101165338624136) (lf 1008892085954936860) (lf 101165338624136) (lf 101165338624136)) (node (lf 1432179870104240182) (lf 9150593979034708475980) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 123710025195679) (lf 1130534361507938372) (lf 123710025195679) (lf 123710025195679)) (lf 3211583)) (node (node (lf 10773132750418740527108) (lf 8265042163909842763828) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8412670172896167501956) (lf 1117019159479009382) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1876169) (lf 6789095450437302304780) (lf 1876169) (lf 1876169)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 774704908015599644) (lf 2483200005) (lf 2483200005)) (node (lf 16040468655) (lf 981890277923356730) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 134701985955862) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1071957873766367264) (lf 2056411) (lf 2056411))) (node (node (lf 11879456909) (lf 1008926173499752538) (lf 11879456909) (lf 11879456909)) (node (lf 1107989974287311026) (lf 1026926275673751616) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 66526963769431) (lf 1103512761730449446) (lf 66526963769431) (lf 66526963769431)) (lf 3244315)) (node (node (lf 981870491076804746) (lf 864785690750566444) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362592289) (lf 1035944469642133588) (lf 4362592289) (lf 4362592289)) (node (lf 6510288929) (lf 6789068426640514777096) (lf 6510288929) (lf 6510288929)) (lf 3211601)) (node (node (lf 161631833481250) (lf 1026919678603984948) (lf 161631833481250) (lf 161631833481250)) (node (lf 1477229061658452036) (lf 137997836353544) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 62129856897103) (lf 7674674273965792755724) (lf 62129856897103) (lf 62129856897103)) (lf 85771235967004))) (node (node (node (lf 145140366778372) (lf 1026919681288339508) (lf 145140366778372) (lf 145140366778372)) (node (lf 106114751783085) (lf 1008926169741606970) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078771784) (lf 1130507970409906202) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1040497) (lf 8781505954281794551846) (lf 1040497) (lf 1040497))) (node (node (lf 14161240211) (lf 136349643374704) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 9150503904843137646664) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733373595) (lf 1130507971886301232) (lf 121510733373595) (lf 121510733373595)) (lf 3211559)) (node (node (lf 990895282651873420) (lf 9150539918246993887276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14161584323) (lf 9150621006130030886998) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 747672310840082440) (lf 15504007331) (lf 15504007331)) (lf 3342681)) (node (node (lf 12416508041) (lf 1035927976698921014) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 1103496267042521096) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856716849) (lf 738671708655091732) (lf 62129856716849) (lf 62129856716849)) (lf 981884783653765174))) (node (node (node (lf 1400971) (lf 117657945423930) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 136347898544186) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 138002668584992) (lf 14430150867) (lf 14430150867)) (node (lf 3293443) (lf 882806687940509752) (lf 3293443) (lf 3293443))) (node (node (lf 117110136348821) (lf 8265006121918684200988) (lf 117110136348821) (lf 117110136348821)) (node (lf 1414164371814629418) (lf 1008916276150272072) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14832803997) (lf 134702523154488) (lf 14832803997) (lf 14832803997)) (lf 3375413)) (node (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853827) (lf 9150612004428334268512) (lf 117111478853827) (lf 117111478853827)) (node (lf 1958119) (lf 6272559594774731063308) (lf 1958119) (lf 1958119)) (lf 3539301)) (node (node (lf 10994520700901422022666) (lf 900819988549009462) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535388921869) (lf 1130500272888872972) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 999883785980035094) (lf 2023603) (lf 2023603)) (lf 105560230330379))))) (node (node (node (node (node (lf 286725) (lf 1008916274136809483) (lf 286725) (lf 286725)) (node (lf 95669055742114) (lf 918834387998048310) (lf 95669055742114) (lf 95669055742114)) (node (lf 114912724082885) (lf 1103496267310956556) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 1071961172301299734) (lf 1859763) (lf 1859763))) (node (node (lf 9887797112474035109892) (lf 10201579578) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 9150485886046581620800) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 1130496975964553252) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 1071957873766629432) (lf 3227913) (lf 3227913))) (node (node (lf 7822230218758660702340) (lf 7822320292945868685340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953559213) (lf 1035937872975020104) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701911) (lf 1130534360702631992) (lf 69825498701911) (lf 69825498701911)) (lf 3522869)) (node (node (lf 15235063971) (lf 819754096684089396) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 123153758945376) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007335) (lf 7453151215494289850380) (lf 15504007335) (lf 15504007335)) (lf 3441003))) (node (node (node (lf 1597587) (lf 1117018061242564708) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 9150620988537844842550) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1130504671472320532) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 8781397861293667696666) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1026937273474383956) (lf 1302673) (lf 1302673)) (node (lf 34638307581975) (lf 8486484164185122619456) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269653250196) (lf 1103483074916057126) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3178773)) (node (node (lf 50029725442067) (lf 85770363551772) (lf 50029725442067) (lf 50029725442067)) (node (lf 864796144030826654) (lf 1117004866230616140) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708973726) (lf 1130534361910591562) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3195205)) (node (node (lf 12148121765) (lf 918833288486420532) (lf 12148121765) (lf 12148121765)) (node (lf 15503909071) (lf 136347495825514) (lf 15503909071) (lf 15503909071)) (node (lf 1630363545429098538) (lf 882782497342226444) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))) (node (node (node (lf 11074084997) (lf 1035913686403563548) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 105560632983610) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 138002265882646) (lf 1712209) (lf 1712209)) (node (lf 2007261) (lf 6789167522324991524902) (lf 2007261) (lf 2007261))) (node (node (lf 936845489248239752) (lf 123155503775840) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 35737953558581) (lf 9150620994035402981440) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769417) (lf 1130507971483648042) (lf 66526963769417) (lf 66526963769417)) (lf 3522845)) (node (node (lf 15944730714125) (lf 864785693569187884) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389105) (lf 116556689129556) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101313232) (lf 6051225685288554807304) (lf 15101313232) (lf 15101313232)) (lf 3375445)) (node (node (lf 12282355879) (lf 1035926878798266420) (lf 12282355879) (lf 12282355879)) (node (lf 13490495625) (lf 1103475376321282056) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 6051225691885624573972) (lf 69826438291535) (lf 69826438291535)) (lf 981879286095626284))) (node (node (node (lf 10268844169) (lf 98966248079412) (lf 10268844169) (lf 10268844169)) (node (lf 12953460881) (lf 123152819290170) (lf 12953460881) (lf 12953460881)) (node (lf 123709085524113) (lf 1130525562596212762) (lf 123709085524113) (lf 123709085524113)) (node (lf 991297) (lf 7010591503803715354666) (lf 991297) (lf 991297))) (node (node (lf 10182981046450943836164) (lf 774704904928591900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288703129) (lf 9150539933640156676168) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956933029609626) (lf 1130517867491098672) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195179)) (node (node (lf 14966841503) (lf 1026915280557473836) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1117010363788755030) (lf 15235375299) (lf 15235375299)) (node (lf 1603336999258325028) (lf 882780299661443080) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539291)) (node (node (lf 1450149) (lf 7379562420672666271798) (lf 1450149) (lf 1450149)) (node (lf 99740291179273090748661770) (lf 1130534357481406472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 792714904183635988) (lf 811059) (lf 811059)) (lf 100064014286859)))) (node (node (node (node (lf 286739) (lf 1008923973604081750) (lf 286739) (lf 286739)) (node (lf 95668988559498) (lf 963870383332311094) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323589) (lf 1130534357749841932) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 1071971067906097174) (lf 2007269) (lf 2007269))) (node (node (lf 112710479126669) (lf 1116998270905679936) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 9150503900445091135552) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1744981) (lf 1130507971080994852) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 8191291225207982391364) (lf 3178765) (lf 3178765))) (node (node (lf 152837887811602) (lf 8265096193911231774748) (lf 152837887811602) (lf 152837887811602)) (node (lf 12684992669) (lf 1117002666804641864) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418639) (lf 138001460691006) (lf 69825364418639) (lf 69825364418639)) (lf 3309881)) (node (node (lf 12013887651) (lf 8265006135112823734324) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289221) (lf 1035953267077333092) (lf 117111747289221) (lf 117111747289221)) (node (lf 16711999717) (lf 8781316788803793485836) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 872488965) (lf 9329164394) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 100064014712886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 1130525562193559572) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 8781415875692177211418) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433739) (lf 116558434123860) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 981890280339488832) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967038163) (lf 1130511269750145062) (lf 14967038163) (lf 14967038163)) (lf 3211543)) (node (node (lf 10404368996933625331722) (lf 9150395803058917769260) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 864796144030826654) (lf 963886876946251860) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 138003608223832) (lf 1843297) (lf 1843297)) (lf 3490121)) (node (node (lf 15369412773) (lf 954862085505450036) (lf 15369412773) (lf 15369412773)) (node (lf 126458200178888) (lf 1103458883646619656) (lf 126458200178888) (lf 126458200178888)) (node (lf 15906480301) (lf 6789167508031340363788) (lf 15906480301) (lf 15906480301)) (lf 85772108652572))) (node (node (node (lf 13221601413) (lf 810742501127651372) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446957) (lf 954875276826345530) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 137999044313114) (lf 53331750395977) (lf 53331750395977)) (node (lf 1810621) (lf 7231952430489609371686) (lf 1810621) (lf 1810621))) (node (node (lf 1812127763) (lf 125354527031396) (lf 1812127763) (lf 1812127763)) (node (lf 1405158271937331252) (lf 105561572851776) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 12691900407449987481672) (lf 1130517867088445482) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3277089)) (node (node (lf 86322065875085) (lf 7822320301741961707564) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304816) (lf 981902374027870294) (lf 106115624304816) (lf 106115624304816)) (node (lf 7181475939) (lf 6789095448238279049224) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 11879637157) (lf 98964503134260) (lf 11879637157) (lf 11879637157)) (node (lf 14027399365) (lf 1103483072902791176) (lf 14027399365) (lf 14027399365)) (node (lf 16040902862) (lf 8781343814799604269076) (lf 16040902862) (lf 16040902862)) (lf 1116987274916986924))) (node (node (node (lf 1138699) (lf 1008906382290452534) (lf 1138699) (lf 1138699)) (node (lf 3959857203) (lf 126450951569466) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322190992) (lf 138000118136864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 828759094365454384) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283283) (lf 819740901605031964) (lf 117110136283283) (lf 117110136283283)) (node (lf 136901614280857) (lf 963880278936961096) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832853205) (lf 1130534360165761072) (lf 14832853205) (lf 14832853205)) (lf 3326251)) (node (node (lf 158336117121052) (lf 9150620983040286703660) (lf 158336117121052) (lf 158336117121052)) (node (lf 55530505183301) (lf 1035947768579670106) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369543845) (lf 8191291192222633558024) (lf 15369543845) (lf 15369543845)) (lf 3318163)) (node (node (lf 12416589961) (lf 8265006136212335362102) (lf 12416589961) (lf 12416589961)) (node (lf 120410416439491) (lf 1130488178260787212) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 8781478922788425629716) (lf 2056437) (lf 2056437)) (lf 119856096297018)))) (node (node (node (node (lf 1138821) (lf 119856096428122) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 981884782781349942) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 1103472078591655956) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523817079) (lf 828746997589868570) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552966797) (lf 963880281621315656) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424759956) (lf 954868681635692608) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1531270608053633044) (lf 1130517866685792292) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 999913472794493008) (lf 3293453) (lf 3293453))) (node (node (lf 101165338624136) (lf 9150548916650155622428) (lf 101165338624136) (lf 101165338624136)) (node (lf 69823350956091) (lf 9150539935839179931724) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357382577635406) (lf 1103496271069052996) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473723)) (node (node (lf 55528894275619) (lf 9150449850652492824628) (lf 55528894275619) (lf 55528894275619)) (node (lf 8412634141899923931268) (lf 125352782200932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892553) (lf 792710503452557324) (lf 1892553) (lf 1892553)) (lf 3473779))) (node (node (node (lf 1409392645) (lf 9329164400) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 900825483422728250) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 137999715434518) (lf 14966989007) (lf 14966989007)) (node (lf 8120901689) (lf 8781478926086960513050) (lf 8120901689) (lf 8120901689))) (node (node (lf 1695919) (lf 117657945636950) (lf 1695919) (lf 1695919)) (node (lf 135802505322663) (lf 1008911877164236864) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603593) (lf 134701315194918) (lf 48934106603593) (lf 48934106603593)) (lf 3326231)) (node (node (lf 711654513434574986) (lf 819749697698054188) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738356228129) (lf 1008922873220038740) (lf 35738356228129) (lf 35738356228129)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801)) (lf 3391821)) (node (node (lf 125905692565637) (lf 1008905280094470196) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 134699301388296) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574827) (lf 792710506137124876) (lf 69826572574827) (lf 69826572574827)) (lf 136349643530360))) (node (node (node (lf 7231862348606289805445) (lf 1026915283241828396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 167133284139057) (lf 116556688949306) (lf 167133284139057) (lf 167133284139057)) (node (lf 12396644407632502292552) (lf 1103478676064174106) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523604031) (lf 8191183122324250886182) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013707411) (lf 1117019161626607718) (lf 12013707411) (lf 12013707411)) (node (lf 12416639157) (lf 8043699260418551283784) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 1130534359763107882) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 846763051944411276) (lf 900814491930394668) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5033730115) (lf 1008923972731666518) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 6789149491433807593480) (lf 15369789635) (lf 15369789635)) (lf 3211609)) (node (node (lf 12416589991) (lf 954863182198292534) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 1103489669972656136) (lf 1663051) (lf 1663051)) (node (lf 131407076245678) (lf 882786895388737556) (lf 131407076245678) (lf 131407076245678)) (lf 864791188308672523))) (node (node (node (lf 614411) (lf 100065759707190) (lf 614411) (lf 614411)) (node (lf 12282405043) (lf 8456585274) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 138001057775648) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 8781505964177399201848) (lf 3227907) (lf 3227907))) (node (node (lf 117108257235077) (lf 981870486714007580) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 981894678385999944) (lf 16711622809) (lf 16711622809)) (node (lf 15101305037) (lf 1130514569493037112) (lf 15101305037) (lf 15101305037)) (lf 3244337)) (node (node (lf 1335331) (lf 94566456623148) (lf 1335331) (lf 1335331)) (node (lf 97926090784102505085681668) (lf 119855224062042) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1612353545167495266) (lf 666609712812425228) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3391845)) (node (node (lf 828759099600830600) (lf 864791191529979958) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982089117834) (lf 1130494775330652172) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056439) (lf 765696601867108374) (lf 2056439) (lf 2056439)) (lf 136348770959418)))) (node (node (node (node (lf 1204363) (lf 123154631360608) (lf 1204363) (lf 1204363)) (node (lf 97318390292645) (lf 1026920778115612726) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 1130496974890811412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800679) (lf 6789149501329412243482) (lf 8523800679) (lf 8523800679))) (node (node (lf 7527046286980976582794) (lf 1117002668952191048) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 34638441930791) (lf 963875880890449984) (lf 34638441930791) (lf 34638441930791)) (node (lf 1098999269653364932) (lf 1130534359360454692) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3244303)) (node (node (lf 12349284488) (lf 9150593952646429409308) (lf 12349284488) (lf 12349284488)) (node (lf 1432213955031851066) (lf 9150611993433217990732) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 123710025162959) (lf 1130517869235929162) (lf 123710025162959) (lf 123710025162959)) (lf 3244351)) (node (node (lf 10773348923200854310916) (lf 900818889037381684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052547) (lf 126452293779558) (lf 14430052547) (lf 14430052547)) (node (lf 2040009) (lf 7231817308207136849932) (lf 2040009) (lf 2040009)) (lf 3375481))) (node (node (node (lf 4630683653) (lf 864776900563173404) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 1008911876090232890) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 138000520839190) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 6789149506826970382372) (lf 2056429) (lf 2056429))) (node (node (lf 14026940557) (lf 119856968843354) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277862) (lf 9150611986836148224064) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (lf 3277083)) (node (node (lf 981871590588432522) (lf 981879282807029804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35737953509409) (lf 1035944470044786772) (lf 35737953509409) (lf 35737953509409)) (node (lf 123710025212113) (lf 666607517547266056) (lf 123710025212113) (lf 123710025212113)) (lf 3244369)) (node (node (lf 161635054706722) (lf 1026919679543509044) (lf 161635054706722) (lf 161635054706722)) (node (lf 1477229061188648968) (lf 1103472077786349576) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 69826572574799) (lf 828739303156154380) (lf 69826572574799) (lf 69826572574799)) (lf 85771236016156))) (node (node (node (lf 145140366778372) (lf 1035926880543096884) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953460911) (lf 1035947767908483130) (lf 12953460911) (lf 12953460911)) (node (lf 123709085573325) (lf 1130511268944838682) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040481) (lf 7674728331454972461094) (lf 1040481) (lf 1040481))) (node (node (lf 945853788618653843) (lf 10201579632) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 12416639129) (lf 918844283602698312) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1103489672657010736) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 8117414155484147122316) (lf 963864885774172204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15235326147) (lf 1035945570495938646) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 6494019600652427411464) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359067)) (node (node (lf 1515687) (lf 100062672142390) (lf 1515687) (lf 1515687)) (node (lf 58829979623499) (lf 1130517864806744072) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 6789149498030877360148) (lf 7583965233) (lf 7583965233)) (lf 1008906381418037302))) (node (node (node (lf 1663115) (lf 123155503644730) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 7822320312737077985344) (lf 12282388627) (lf 12282388627)) (node (lf 14698586323) (lf 138003608223776) (lf 14698586323) (lf 14698586323)) (node (lf 3318163) (lf 8781532985775163473976) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283269) (lf 864776897476165660) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629402) (lf 1026930673720262728) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832738461) (lf 138001058037816) (lf 14832738461) (lf 14832738461)) (lf 3391797)) (node (node (lf 3422871587) (lf 8486322028001467220020) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289283) (lf 1026943868799320160) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 6493920523659648335884) (lf 16040911015) (lf 16040911015)) (lf 3359079)) (node (node (lf 10994736873683535806474) (lf 900819989488533558) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 1130504670935449612) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 828753594659684374) (lf 2056419) (lf 2056419)) (lf 105560632983563))))) (node (node (node (node (node (lf 548869) (lf 112159515082828) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 954863184077553718) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724082829) (lf 1130517865075179532) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 107758045659158) (lf 1728691) (lf 1728691))) (node (node (lf 9887797121270128132100) (lf 954868684320047168) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638464533) (lf 900825487046672448) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 1130500274499485732) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 8781532989073698357310) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957683957892) (lf 9150485866255372320796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953559197) (lf 1035937873914544200) (lf 12953559197) (lf 12953559197)) (node (lf 52232909938767) (lf 1130511271360757822) (lf 52232909938767) (lf 52232909938767)) (lf 3424567)) (node (node (lf 11476983971) (lf 98963160514612) (lf 11476983971) (lf 11476983971)) (node (lf 125908377215173) (lf 1117015861346893920) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577847527) (lf 7674512144379207122956) (lf 16577847527) (lf 16577847527)) (lf 3457387))) (node (node (node (lf 1597603) (lf 125353654730852) (lf 1597603) (lf 1597603)) (node (lf 130303739076749) (lf 1035927978309894198) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 1130507970007253012) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 6789167515727921758234) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1035944472729141332) (lf 1433745) (lf 1433745)) (node (lf 93696104730989123407855654) (lf 981890278997311552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1130504672680280102) (lf 1761367) (lf 1761367)) (lf 3195157)) (node (node (lf 50031738724379) (lf 1116978477548830748) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550638) (lf 8265105231896812109908) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 134704133767248) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 11611185285) (lf 8265096207105371308084) (lf 11611185285) (lf 11611185285)) (node (lf 117661570236610) (lf 8456634474) (lf 117661570236610) (lf 117661570236610)) (node (lf 1630361895557480490) (lf 7231862344203410636812) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 85772108431388) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 1116998268757737530) (lf 16040583343) (lf 16040583343)) (node (lf 53331750412361) (lf 138002668584982) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 7010528451209908797478) (lf 2007229) (lf 2007229))) (node (node (lf 1204243) (lf 1117015863091724384) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1035933475868033088) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438565960) (lf 1130511270018580522) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3178785)) (node (node (lf 18143888187405) (lf 864785693971841068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 1117009263874408532) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101296848) (lf 6125012661583527231496) (lf 15101296848) (lf 15101296848)) (lf 3391829)) (node (node (lf 15503581351) (lf 98963563561012) (lf 15503581351) (lf 15503581351)) (node (lf 1712329) (lf 1130496974085505032) (lf 1712329) (lf 1712329)) (node (lf 13503521126143666995278) (lf 6272586620770541846548) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1035922481624170540))) (node (node (node (lf 13490069641) (lf 900819991233364022) (lf 13490069641) (lf 13490069641)) (node (lf 864788446912544912) (lf 1117015860944044090) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322191048) (lf 1130534358689366042) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 925793) (lf 7231952432688632627242) (lf 925793) (lf 925793))) (node (node (lf 10182981059645083369476) (lf 810733702350274588) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136902151184565) (lf 954873080621727816) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224362949183415074970) (lf 134701986283568) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331)) (node (node (lf 122058542669978) (lf 1026915281496997932) (lf 122058542669978) (lf 122058542669978)) (node (lf 1613893) (lf 1008926170815397978) (lf 1613893) (lf 1613893)) (node (lf 195719848296484) (lf 8191237149027105013768) (lf 195719848296484) (lf 195719848296484)) (lf 3162463)) (node (node (lf 12416491657) (lf 7527136373262611120182) (lf 12416491657) (lf 12416491657)) (node (lf 99740291233317385855918090) (lf 1103463281961631756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 7231952420594004721684) (lf 679987) (lf 679987)) (lf 100064887291958)))) (node (node (node (node (lf 548883) (lf 117657073172566) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 9150548930943806783542) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 137998641578004) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 130849266401302) (lf 2007253) (lf 2007253))) (node (node (lf 112711552868493) (lf 105563317846080) (lf 112711552868493) (lf 112711552868493)) (node (lf 1387139475112755220) (lf 7896161332227578953792) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48933972254741) (lf 1103489671851704356) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 999906875724726340) (lf 3195149) (lf 3195149))) (node (node (lf 1252047979033059346) (lf 9150539909450900865052) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 864795044384964764) (lf 109959619412040) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 12913153249393756520526) (lf 1130525565012131902) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3359035)) (node (node (lf 15235113123) (lf 8486367063997741006900) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311429) (lf 125351842627684) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023753) (lf 693631310174011404) (lf 15504023753) (lf 15504023753)) (lf 3359091))) (node (node (node (lf 1409359877) (lf 136347495825419) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1116992771199991862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449862223) (lf 1130534358286712852) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7453313352777456877594) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 981902376712224854) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 8412724209487914467392) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716439) (lf 1130514568285077542) (lf 16577716439) (lf 16577716439)) (lf 3227927)) (node (node (lf 10404369013426366930954) (lf 819749694074175532) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 105015575691422) (lf 9150566961834990714964) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332690018385) (lf 134706147213400) (lf 53332690018385) (lf 53332690018385)) (lf 3162443)) (node (node (lf 15369281669) (lf 963869283820683316) (lf 15369281669) (lf 15369281669)) (node (lf 126458200178882) (lf 1130480481410842632) (lf 126458200178882) (lf 126458200178882)) (node (lf 130307430383788) (lf 7231889365801174908940) (lf 130307430383788) (lf 130307430383788)) (lf 94568201674796))) (node (node (node (lf 11074183301) (lf 900814493675225132) (lf 11074183301) (lf 11074183301)) (node (lf 167130062790700) (lf 981896874993221690) (lf 167130062790700) (lf 167130062790700)) (node (lf 62127843418185) (lf 1130493676758532122) (lf 62127843418185) (lf 62127843418185)) (node (lf 1126034063100707004) (lf 7453313359374526644262) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3422773267) (lf 1117018062114979940) (lf 3422773267) (lf 3422773267)) (node (lf 11511308769138242404404) (lf 1116998268758130752) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1794139) (lf 138000118513706) (lf 1794139) (lf 1794139)) (lf 3293473)) (node (node (lf 103914386186389) (lf 8265042159511796252716) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624272048) (lf 9150566962934502342742) (lf 106115624272048) (lf 106115624272048)) (node (lf 6778806339) (lf 7010456377123196321800) (lf 6778806339) (lf 6778806339)) (lf 3539285)) (node (node (lf 12416508069) (lf 1116991672091082804) (lf 12416508069) (lf 12416508069)) (node (lf 114912455598217) (lf 1130504670667014152) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040902830) (lf 738671705165398036) (lf 16040902830) (lf 16040902830)) (lf 94567329153068))) (node (node (node (lf 106507) (lf 1026920780799967286) (lf 106507) (lf 106507)) (node (lf 3557187603) (lf 126452293746746) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322158224) (lf 134701985955872) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3187075) (lf 8781478938181588418608) (lf 3187075) (lf 3187075))) (node (node (lf 99516339658901) (lf 819740902544556060) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 9150548940839411433544) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 1103486374658949176) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 1297089473536073756) (lf 94565517049900) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 55531042054213) (lf 119854284488794) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 999873890375893000) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342687)) (node (node (lf 1515697) (lf 8412580088802280210486) (lf 1515697) (lf 1515697)) (node (lf 8043708269824413548682) (lf 137998104789004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007267) (lf 882786896731209748) (lf 2007267) (lf 2007267)) (lf 7114014731)))) (node (node (node (node (lf 1204357) (lf 119856096477274) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1008906379606097974) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 1130493676355878932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147495) (lf 882790193923620890) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 1008916277895102536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 9150539929242110165056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531272257522401300) (lf 134701180977188) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 1071971067906162768) (lf 3326221) (lf 3326221))) (node (node (lf 10268868744) (lf 963856090620674076) (lf 10268868744) (lf 10268868744)) (node (lf 69823350956087) (lf 9150548943038434689100) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195735) (lf 134703328460868) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)) (node (node (lf 55528894341157) (lf 864790092957876276) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 1117018060370149476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711983305) (lf 6051225687487578062860) (lf 16711983305) (lf 16711983305)) (lf 3506547))) (node (node (node (lf 2483134469) (lf 136347898544139) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 954868679756480570) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 137999849668630) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264353848) (lf 855768597501820954) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 927837191354318986) (lf 1117010365533585494) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 855785096552530086) (lf 9150593972437638709312) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426882133) (lf 137999850078246) (lf 66526426882133) (lf 66526426882133)) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 9150404810258172526636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738356162593) (lf 9150611997831264501844) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510338081) (lf 630578720528236552) (lf 6510338081) (lf 6510338081)) (lf 3457357)) (node (node (lf 8412526040113556504708) (lf 9150593965840568942644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 137997836271624) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856929871) (lf 7231952416195958210572) (lf 62129856929871) (lf 62129856929871)) (lf 10201686142))) (node (node (node (lf 1122313) (lf 94568201453612) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154988) (lf 117655261069370) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12396716465226540220488) (lf 1130500273828397082) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826438225983) (lf 8781478932684030279718) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161191059) (lf 126454038773862) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8265060189303468556360) (lf 12953526455) (lf 12953526455)) (node (lf 1558295504352788506) (lf 1103483075587145776) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227941)) (node (node (lf 990878240020267148) (lf 918828889097732140) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1614019) (lf 1026938370301657174) (lf 1614019) (lf 1614019)) (node (lf 15369789603) (lf 7231871349203642138632) (lf 15369789603) (lf 15369789603)) (lf 3227993)) (node (node (lf 11879637129) (lf 981884780365168694) (lf 11879637129) (lf 11879637129)) (node (lf 50033081294923) (lf 1103492968507588616) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407076245678) (lf 1071938082556870676) (lf 131407076245678) (lf 131407076245678)) (lf 864791193341919286))) (node (node (node (lf 1155211) (lf 105563317338170) (lf 1155211) (lf 1155211)) (node (lf 12148170915) (lf 136347495825466) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 138001460477984) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 7453367412465659838520) (lf 3252619) (lf 3252619))) (node (node (lf 117110136316053) (lf 85770363158556) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576050203) (lf 1008916275210747976) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304989) (lf 1103496270263746616) (lf 15101304989) (lf 15101304989)) (lf 3260721)) (node (node (lf 2617548835) (lf 1116987274044571692) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943859833552900) (lf 1117012562812010586) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892579) (lf 6051198665889813790732) (lf 1892579) (lf 1892579)) (lf 3457381)) (node (node (lf 1400875) (lf 9150449851752004452406) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1130496974353940492) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 792718200033984534) (lf 2023651) (lf 2023651)) (lf 9329164346)))) (node (node (node (node (lf 1335435) (lf 1117015862219309152) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 9150611981338590085174) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1103478675661520916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523800663) (lf 7453232287984164061210) (lf 8523800663) (lf 8523800663))) (node (node (lf 7527046286980775231620) (lf 109961364357192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 34638441930775) (lf 963875881829974080) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269653364884) (lf 1130496976098770982) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3260687)) (node (node (lf 101165338624136) (lf 1008892086894460956) (lf 101165338624136) (lf 101165338624136)) (node (lf 1432213955031851062) (lf 1035940072937799756) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 123710025162911) (lf 134703731114058) (lf 123710025162911) (lf 123710025162911)) (lf 3277119)) (node (node (lf 11611185315) (lf 9150485879449511854132) (lf 11611185315) (lf 11611185315)) (node (lf 14430101705) (lf 1117019159479058534) (lf 14430101705) (lf 14430101705)) (node (lf 136354878750920) (lf 738667307118886924) (lf 136354878750920) (lf 136354878750920)) (lf 3408249))) (node (node (node (lf 4630814725) (lf 900805697582202908) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 1026926274868150330) (lf 12819226795) (lf 12819226795)) (node (lf 1827023) (lf 134702522892310) (lf 1827023) (lf 1827023)) (node (lf 2056413) (lf 765702102512386084) (lf 2056413) (lf 2056413))) (node (node (lf 11879456905) (lf 1117012564556841050) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287311014) (lf 1026926276613275712) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332287332425) (lf 1130500274902138922) (lf 53332287332425) (lf 53332287332425)) (lf 3375389)) (node (node (lf 1286173) (lf 94565114003500) (lf 1286173) (lf 1286173)) (node (lf 4362477601) (lf 9150621005030519259220) (lf 4362477601) (lf 4362477601)) (node (lf 123709958095056) (lf 693629111150755848) (lf 123709958095056) (lf 123709958095056)) (lf 3260753)) (node (node (lf 161635054829607) (lf 1035926877456089140) (lf 161635054829607) (lf 161635054829607)) (node (lf 12101460473106039078920) (lf 1130493675550572552) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438324327) (lf 8781478918390379118604) (lf 69826438324327) (lf 69826438324327)) (lf 1116978478823964700))) (node (node (node (lf 17717329929) (lf 98966247915572) (lf 17717329929) (lf 17717329929)) (node (lf 12953460909) (lf 119853881704506) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 1130514567479771162) (lf 123709085573321) (lf 123709085573321)) (node (lf 1040449) (lf 882796792335859750) (lf 1040449) (lf 1040449))) (node (node (lf 1220629) (lf 136349643423864) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 7896161336625625464904) (lf 16711622839) (lf 16711622839)) (node (lf 122610245001371) (lf 1130511270421233712) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 990895282651824268) (lf 9150548925446248644652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1663171) (lf 117656200757334) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7674674271766769500168) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 1368201) (lf 100063074795574) (lf 1368201) (lf 1368201)) (node (lf 58829979639883) (lf 134699301928968) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 747678907909849108) (lf 974931) (lf 974931)) (lf 100064887128118))) (node (node (node (lf 1155085) (lf 125354526933050) (lf 1155085) (lf 1155085)) (node (lf 819754100241744018) (lf 8043681241621995257920) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916739) (lf 138004682096672) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7674755362948341383224) (lf 3350935) (lf 3350935))) (node (node (lf 6641530511650192507012) (lf 864776897878818844) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814563866) (lf 9150611991234194735176) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1826911) (lf 1103503966845255736) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 11208532131) (lf 819754095341912116) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1035951067114553440) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023655) (lf 6789068428839538032652) (lf 2023655) (lf 2023655)) (lf 3408231)) (node (node (lf 10994736881380184383498) (lf 7822338321638029361206) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 44535388872717) (lf 1130507969470382092) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 855777391849848854) (lf 2056403) (lf 2056403)) (lf 1116998270033264704))))))
set_option maxRecDepth 524288 in
private def p31264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc19884231eb305ac7abc0a1040b3cd43634195832a3d4414d8c7f0c8218042fa8c4b057a090c195833106a2081408586ab0cde1b1c0b5813f1eaa319c7938143017630327aac63b1ea701e409c4f279e4e050c03b8c0c9ea319041938f4f865e08e41a8419591ca33540ca8ced068a0c9c14d82ad197a05ec0f081ed037632745f28f2d8db200c433cc66f0d0201620cac8e519aa06541088c9d0426303402580770cf218ec63f81e717ca3cb409f8097014a3c7c09c829b055a319c6258cbd1da303340bd8ed09e5b01cc796816502c234cc6258c671e873c8c79fc0cd01423cc634c869b0d3a19bc33986770d8e1ae4357816d025a14040864f2d80e60cbc19582ad066232f40bd84489e4305847894679832a239466a8073014e02b41218239197a33b40bd821104263274606804b012e04fc7908327066231fc22481e717c911260b586c70d961b3433786770cf21a6436c86850dee02840de805f00b209542b88449006634ac75d8d1a9e43239466a8195047233b41088c9d048632f40bd829b1896079c5f28f1b83761b6433786811da23c5e00180589da3042c4b3c1bb12c31ac43c486de9287042c02c87c58d561e163d286808ea31b240ccc7a70d4d065631d819512c21d440cc865f12851d4631d87c5014a05940b08d331896319c0668f2d1e410be61fb83e28333190430085f503320cbc16b82bd03b20d420ccc331033106564728cd500e606543e78f430ea20cc47a882f88ea306547a1832b0486252c19386010bea0af416f866512ed168e3d5878e85f3065430085f51da20d1468282f909a30cbc232c1d905790be678d896712e215344a088e519aa05940b083231a66312c633893909a6134417c82a30b4611943a887849da30cc44728cd500e633b476881651a663c8c79d4ed18c823ab6197895785ae0d42472c07b1e7d1b4e3208350859f101c1f941959e8618ec62586d31a66065419580b5047e14ac66a84a71e9e081606380cd1e2d06567a18331032a066605380ad016a08e411f8ced19aa01cc798419586621b4c6998c4b1e863c6c4b3863b0c0217d4197829b05ae341415e81c3040a33547a98c67019a042c0ca83530332349403e8ed083330f843e488e4832b1ab433986710d5619bc34680cd00e60654015801302f23274027804b185e30340a28082832b0cc435586ad0cde19cc384867112ae06dc1678199193a0654009495786620a041664199836e0b3c0cc8c9c91cb319c1f083db127e255c093843f11ca3ab405b42cf8cb20b3a7a9cd050c8218ec30085ed00f204f400b80c701a630bc14a81b70216327435582870cde1c2416646d398963d0c78d86410c7618042f685091e8e01d42698c6700f204f479f80170046031c0698cd5185e3d3c1988f53065e0a6c16b81131a0a0a5435581b70cde32743698179050e00ec0cd4f5380f23d4605380b5047233b4798cf3118fd3d3e193832b0536090c0898cbd1e9b1acc0bd8f4b83763d2633e86e09e8f18ec7904f458862150a7a1c63b02ca05846998c6709a63c823c1c7a90f053d0637080a10cfa1a8279fc23f04113cf60bd81ba9e77093c79cc0a11e6f1bc479ac7a50d313cce31d824f0de219bc34c80a1084a3c82798c63b049e1bc437b866f0cf21a6436680a11e4634cc293852d02de04fc793813918cd3cbe0f283509e5b319c63f8f271e4601c4269812d0d723cae3398f298d360282793c13f0282050c6178c0d1e4b012404b4f238c7610ac790cee91a493c7e05280a7065d3c761568d049e37166478ccf0f1e293c5e7898c669e2b25dc32d89729e2718ec788c07902793c3e32c866112e93c362ff85f507520eac21f84b0865310fc29f4327865202c41934f0b848e175c059832a9e13183c1c184f909393bfe77f870e831306240c586089d5b0c1c7564f0780ca0472782c12702911bf63d486fc85b718ac30582db0c713c0e0c180289e03183c23d84fb01e2127a77fc7ab0df53bf623b84928e931e843a4496792ce196c4b247938ec61dc438b475d8f561d723a8c7a10f2512ae25587450f561d4277dc6c10dff1e8437f4ef988f2135277bc023004a1572756c4fd011a056a2f7c5fd0bde3ab277ac3070c9d080e11f820288e308f4103446788ce02a42384ef3896a3bc623a84909ddf005c01283928443060411082029ddb0a4406a80fe9dd70d7c7624ee980fa10e41af83f49dcf1844171830305253b9636c8ee38f4a1bc2770c0a50152149a76fc3050c9d3b761d4862d074d3b6e3c486b09db30ea476bc5770afe18220c2c0af0051060e0c181850c113b56316843907513b4e21c83a69da310ec1fa4ecf888602da766c5f70c0612c2765c42508b11d9e3d287669d9313d42104ec7886a11ba762c07d08720fba761c63f0a8d14f629e864e9d8310d423780a50a4d3afe5ec84d317c13af6258862d1d753ade03e83591d6d3aee21983c10a4b0d5c1d445218a4a02cc2904eb388663aca75cc0c1079e01aa75bc40508620fba75ac43307920e9a759c3c908dd17c62d685ff0be23ac627e830d0c9d3abe2ff85f11d5b0c1c27e864e9d57090410447758f521dd2754c4f50c9d3a9e30385f905ba3a960e482bc88cb15342f4445f88be119405b4ea381b604da750c47f090200a274fc5b701413a760c3823d03953a6e25c844d07753a6622784531635) (ReplayFast.packedGroup 6 0x824106820f1fa305d478e4fcf832a3e3a5f8c21117e13f2e0ca8fcb1f1d3f3601780589f97048c0ca842d00ea07cc0f48bc31f06320a7e4c7a70d1d3ce679c82509f8f0a6c79e4a738cb229ca7e2c5630b4717a42d187728ca319445b84fc38b7216cc5b84fc1817a3efe02580969f7b01cc0bd8fab03fa3eee36d8fb98f4e1b927c5cf8b0db93ede0a180a1010a3ed634c87a50d193ece10b82509f6301dc0208096859f10c4167467f814219fc3514faf8d3a02827d6c17504193eae0bd81bc9f3f0f4c03542cf80ee18ec1674f8f8c8218042fa82bd1efb0d441934f7b9ef601dc0918c17032a328c7c78161187a315c0388f7c9f1f3dec03b81951946048c7c7807100e6315c65f8f9d9e2608fc7cbc02304193e3e61e8c171efb028434e86770dba3df41508cd903d207cc7ce4f7d83763cf40ba8cbf047e08327bdc123182e06546518f6517f623940378cbf014205ec037863b0d321a6c33786730d021b947748ce10b4207f410a8c8703d62f2c7a1c02d00b1305e31d842d11c73ba4670419582463dec60b8f65048619047a18351064e0cac14d816502c206547cf8bfa832b190431f815b00e63eac10988e3032a10bc7c78f7d067a3e5a7a1c0730486073c15681db064e0cbc19881651e863e747c78bf11f062eba7cecc871f062f2a7c7c07304263cea7a1c63b085a3ba47a14f7b982e3d94472824302462fdc7c782ad1ef60cba7c7c06f048619041a88c6d065605940b08c3919a23e7462948e398fa31947c7814311c53eae5f58c0b17da10bc7ca4fa981421a6434e866f0cee1a043578fa780b2000c0854f879f0e02827d2c083049e3e8e34787a70de53e8603e8431016d3e7e03982430c820d44638832b02ca058461e8ce918ae3e7621781431e7d3e6e4ef893503f228a27cccf8d01413e5e6268f95819a3e267c480a09f271e6c3574ac395a22b242df8ac29f230cf479d419598663104624833d03293e3e63e833d1a013df66208c59019a042c7be8f8d8d5e3e2e3cd869c9f131a7c76d810a982f074c60b4f878d42094c33ec67d0df13c6e038807318a5305e1218641182e3c6a7c2c287059a042c3848cf98f4a1aaa60bc6410c7a090c03b8f770456048c052816502c23dec0398cf9186a313c6348c99085e3cfc03b813f0282025c0248c1699f3048c12180771eee3dec039816519f233a42178f8303be2f2a7c1c0311f0301647b9c0a11e6b3cd43404cf98246090c03b8f771ef605e40b280b30c8218f4115821103ba19041a8863b19f23dcc7bfcee918f133e60398cf90de219bc34c86e303fa3df419e894b0b8602827becd01085e028267cc0770c76093c128833d0bb633e47b982cf19e93dee0b081650c82314c61c8cd100e2033421780a10d3a19dc35781dd06a20c9c14d810a8d7b1e2435e4f7380e610b42d081fd1e573cac3724f4380e633846488d23042206562178f3a8247190431e81951e8601dc0918f2704863dcc1158f77830e08327b9c1951ee63c9c0918c9d0536312c7bb810b0d5619bc34081d717ca3de601880589eef031c0668f2118cd3dd61a282ad064d3dae772824e9e4f048c64e8cbd02ee3d0c03b8f27032a3dac6768239043e33540398f75065e0a6c0dd86dd0f361a7405b842301413dd60ca8f43043e335403981651a66312c79180a10d3a19dc36e8f3d05360a8419383451a093dce12f83269ed7048c64e8cbd02ee3d0c03b8195041e190431e824b045608fc10680231e42319c0388f1d047e3d0c03b8f2708463c8c05b81651a653c760508f3b0d3a0cc433b83270dba0a6c0dd41239e8606541078223044a33546768073024605946998f2301421a7433b86dd1e3a32f479d8f519e7a0cc414d83269e3b048c7a1819504463354039822519da05946998f2301421a6433786f1041e093c63f8f43032a08946768331067a3c7419341239e86065411286410246090c78dc32f06560ab41a841239e8606541128ced03d62f941118cd5197a05ec7a8813f1eaa319c0258f2700ee0264039820f1e360c9c198824f1e661bc4695866f081e101c33686e31a3634940fd803306aa048c00947858f0a1b627a8cc7f1ed6090c65e8f731ea22f927b9cf43032a088c66a8f6b048632f40bd822519da01cc78d83270662112278dcf43032a088c66a817b05363c6c6254f71867a093a7a8cf43032a088c66a817b044a33b410781e71a0a3d4419e829b1edf093c77281ba9edb1e9436c4f6b9e86065411286411ecf0cbc4ab832a9e870654320863d1e8601ec0558f6b04613d0e606819518fe01bc320863d1ece08c47b5816502c234cc6258c6702863d0a7b5c1951eca31fc11c8c0d041e0cac1988f6b027e050c7aa8c669ed701bc0b586c90ce61a3c041802d03c62f927b4c7a70d713d9e60681951eca31fc11c806f041e18ec10e820d193a008c01380371e42319c0a180830d1a19bc35b8f67065602cc0b283f51a66312c69280cd09a604b27b3c19504be3d96320863d045e08cc03d823f1ec13c9e0ca86410c7a028c05280a70656098c793822f1ec708cc7b0c18104193c9e0ca80a5014e0cac1318ced066202a4051820f0c76023c05e83f31a56349403a8f32832b239466a8c7f032a02940b281611a66312c6338f231e4e01cc79f4f5f8cde3d76363816c9e6303347984f4b81423d2c3504f5b8656)) (q (ReplayFast.packedGroup 6 0x3f5c0b0816518a63c6c632901d1772236443888bd05aa142c42f8f8305ff09b414442a38e120a8c66d81ef0e12038c62d820f054e26fc66242a381c61c2462d8c43041e0a9c66282ff04e61c3c3d586fb0422084c5ff9019184e0324353826d05120b0c4df4287867a31da071c70904e61c4c3d087070e1e1eac37d820f053609c4386902118860a9c66280e31952409467882a3050d40960e781d5191a084466d40e38536408410782a7198a01cc62182a119e2038c108821519b62ffc0f68bd3204a058c6878f83205310ac813cfcf1a11409605d80790c7604f40128f83084602dc1fa823b203f34242168d10854f01e480f40e399e201e41078c8d0512079c0f08bd319b6038c5ff8213198a060410540e3a036310c80c8c2701923f347ff80e2850f0a6c8108ca9054e0a1c811c1d319190a1e161829b204201e410786410bda18040c9829320463c4c0588209198a084410a8cdb17fe075c80c8115184e0a1c42f50238536408403c820f0046082c662821103b2336a810d011202f0584197470d84e20a6c38482730e261e84383870f0f561bec1078c5b11ca0c9c6298f1b18621c343109017054231647eb82e3068a315c108828910bd405e62d829b20220cbc0b28c6501660c9c3208c51054e0b0c1a881cd03ae174c6278bb90246404e2178f828e1b190480b81930e1a0b0c1508351039a3142386cc5905120b8c4e44709841e1c243868319105a404c629820b030e31441528c30a02720b41079013203f082c104802301623c4a809cc39054a0a7c64f8ac383ba330a386c3110c8218042fa8ac3062a1c3480f4ac386220bfa4c8c17504151c3638682d705be2b0a386c70d145909ce30085f504e60c44384830104e209b417f8315132240840e79013058227ca810c6410c0217d480fc2bb203d264630085f51322404c77382bb12fd264632085ed0c0226444f982d50525407e1a589f2a02f18046278ee70422272462b8197172207bc2cc8c59058e2ea2384c3110e120c641898acd1f3619040f7834c9f3719041a54acb83c20d32384c31105fe0c5438449bf85fe083c30085f5137d1c2617f820f0c0217d438489bf8576196c7cd470985fe1c24386c9f305e21964515470985ae0b7c32c8aca85ff18042fa8a2d05760b5c16f8acd0cca2ea2139c6410bda18042fa82fd05fe09cc138826d0d4e28b44e482d5052a0a4c3848ff705751c2630085f518b61c245dc870d057a3fec0e681948e1318042fa81d105791a9e3539017137e2ee4384901d83da079c62b8211189d1c266268c591862042c35586b10f4a1e2438486df059a3cf419e8c5103ae315a80bc20f18b62f4c80b8bff18864064613810b0d561ac43d287890d4a1b7c0718f3d007632a40e88c8ca02f08541098c8d03c6336a353d01718b6406c10780590d021a0c3d287a70db21a9c79e8ca901c62ffc10a8213191a073466d40e380f218ec80c8c2701c604fc09c813b014a005c04b501980f218ec80c501b80f218ec016802f17fe309c80cc0d3029a04ea80bc073202226fc386832b02ca30c4632810b0d621e2434f80a1202b10ac7e78c5e8e1b0cc48098c590da60b34386870b0eda1e2434486df00b23cf40188c51039a313a809c2d705c625fa4dfd01102c2403c4df832aa023091c11c866e937f05847fb86410bda18042fa8ead04ba0d141978295057a07244e385cf137e3dee2dc81229d5b05843208f7b048e3ab2807c1610c82092c33782471ecd4036138831905f9402e1239009886e174a7ffc6a70f4e1a0a7facc530b42317a75fcebf17713df67fa824b0c823df47fa8fff0c0217d415e5007888240162bd85d6a00710dc05b50018886149a7ffc24b1ffb19bc32083511ff70c9c0e48f0a9f9710ac7e54ff981723ec27fbc0d31e413c9605280ab1e493fd67f882471fa23fce05985d29fe3092c3374c11821603340648c109fcb1e943714bf19fca2fc45fb4fef8c763ba46644fed805a02127f5c0a11f163cf27f4c79b0db93f9e0858c389fcb085c1098c849fc71b2c7cec79b0d0901b6036807100e6314464f81611f393f862d08cae9f1f18ec2168fca958302847c681128cdf19bc0ca8ac11f9e32ba337c1951f1e07a43374fdf8f561c3a7e8c32b05ae0cba337c66f1582048c7bd863b03e63ba46488bd902ee00c47e88fdd04a216cc0de86790db13f7637a86778cee1a1402c4fd1841e08444728cc89e3b1a047bc466f832a17d47bd8ac11fa20c9c30082bd0cde048c7e78cc9195e01ec11f8209041a0cac107817502ca05846918c5f085e01c478e4fd99e8206fa7e8cfd115823dec0ca81230c763ba47ec4fdb81660cba7ecccc9195e01ec11f8209041a083c01181751f1e3c8416b8c5f065e01c40b28f1d085e348a7e8c1950cde3e3a7e7c63b1dd119be56081950c7619bc7e5cee9195d19be7bd81e900e62b0431d866f04223d467748c9095872b2c32c8acc9583048c7e78fcb085a01d47e88f7a8ce72b0456185b9159919be0bd81fd0dc61b9433786730de21b6c7a8824e9faf0bbc16e83269fa3028434c869d0cde19dc37886dd1e7a0a6c19383310bb209527e7cfcf024610b403a8fd111ca3f5c0f98bc69faf3e0c0f48c849fa33f3c320863d1fa207a41154fd19eca01dc1078fcb024610b403a8f7b047e3f441064fd583e62eea7e9c07b047e) (ReplayFast.packedGroup 6 0xc544eb501d8d9a1ac4055863b021604440638501202f04ec09f816c981f02ac31d810b02d6031c80e47e9a02e1fa2102c0a1040a05c23f4c12101c605843208c331886303c1a6900f066e25143f4831910012516619816118860cdc0b18c49204202c479d820f054e30e40fc8945149140b62e98c4a981f303c5f5802d02c6312481080b120563e0233cc6790d31303e0b18c49204202c481580a10d321e9434090191f9a303a815c07300de30e47cd8beaa04318ec2158ee91889405e0b082a52036016434087a50d32405a80ec13f0275405e0b081631a1e18ec7748d0900ea404e21580a0a01f336c1528c3c9ffb08e480b4ffb9f261aea7e8c7ef14851bae3b686ea9ec3321c65f807b1ec13efe7df8c66843b060410e4fbf85ee3352393c79b0e4d3ef611a8c9e9f3701dc10f82089efb108c7c78cbd1ef708ec2e94f779f6a02827b3c0c9186d3cd665f82f719b53c9e03d896e97fb04fc0a1897117f9087603d821d04153c2e7f1816a9dc719645ca4ead9f3a1a42608c0cd021529ce0b08239065529b603981fa945b103c69447118f521c42515c16b021627ce7c986ca937f19645af49878e861c8434b497f8cb62b324b8c077017608947df467f8cfe1d0a4b7c187047a083233dc76d0cf5251605981630ba6312432b8c4a92670284438cf3500b51d7e1a283268e8f1ea43af45c58d420282232c7a90e8d09ce136828a827309b417e40e38c76038c143827310e217142328cdb18ee04e405880b302c6343c4a28cc5041a009c0c083f5191a342403a842b126525164a285d31a21251621789708273119463b8cdb10e2190431f863b027a04e4011802501a6057c4a28cc512de401c6888971084610b41fa8d0892e301cc0508f910d3633c43d386e503ba07f40bd8ca892df3314438863b016a0fd4684896f048a32a43698fbc92df336c66280731a2209242168f9112d3077467849458c760a9c1068223012a02d41208c8d07e634446848075085a24ce7c88f8319e223660f98bd28bdb083466244658c82119446c88710c8218042fa863d05820aec0e28f77039e0b5c11585ec88cb21c432086010bea18f419885ed0fde0b0415d81c51eee11922e2c27318b6171449987ef866214343f78a748dc71b8c771824e92671904143827318b6171446cc34d117917162e282730c0217d40e282c08bdb24fc4b8831512891716139828701c617b42e28c508bdb316c43886411eee17b446c893f12e20c544a282d706912366320863d03a608aa2f6cc5718b6190431e85ed0456073c62c8349066622f62868a428bdb17b449f45c5850e09cc32081b9069a1712438c6410c7a01ec03b822f0f9117162e28c4c8ff73cf40dd8fad18a517161398c51050e315c62d80e3066e290c3fd8acd049e3cec18c86f508461e6c36e81bf0ba617146334273850e09cc7be8c5688cb073c115428781c618042fa828720221194438902102c23f4419582bd04be07244b785cf1ef625a2438c0e308ca0a1c8088871117a0c9a438c0e308ca0a1c8088871117b097c472896f18a607646288fbd0ae216e42e78f2690e3038c14386010bea21c4440c1ef057921c6808832b02ca319405581cd03ae3fec7bb8c4f1772048c78d901288cb0a1c30085f512e2097c19381ef08c917b64b8831912651436286831306322b32286ca2d062a27ca143c1ef050d0a8e3348ba6850f19041a586010bea0aec143850d13e62b3418c82a31885143630085f505760a1c2868315062628b2286c6010bea0aec62182a303ca33c432085ed0c0217d4149897f059618e451542a399e20a840ec8ca8850f19042f686010bea29d449f825f04b2290c14381ef0576277418b8c4319e20a841628ca9130e0734149428794e229d4193832b016605842e9850d024621c42dc81c914d9038e30085f501c629d41519011050e40840b08fd1057a07245388a6d0b9e3dea143c2a3050e038c28681d910e330c462c86010bea314415e82a113b90a8e14380e305451fbe18b89dc854729d432085ed0c0217d40f782bb13ba3e6c5218317188633c416282a1130e32a40e98292850f038c53a86010bea0a8c43882870fde336c45e8881148522f6320834c8fdf0a1c53a87ef14860bc453947ef850e29d430085f50fde220618b89dd03ba0b023f7c20f054e1fbc6629025042232a4646817b03ce08045e986e7203619da143ca750c8218042fa83490576290c4ee831719b60a1c678487198ae038c151864114e2093442fc34d14851c3610086e70f361b747d586d38ae21732151c2a30a1b3f5c44042a38cde18042fa86d3064e3fec15e4273a02219040b08f6681c718042fa82a3202209cc071902102c2403c15e832b03b23ab2071c50d01c628b415182730c0217d438682bc8f4319845d3470d83b23ff2286c20f054623946298f1b2022038c3868211042a315c5f68077017630c43d0876d0dc23cf462881d7177200c47c1805908461a0405b87a502ca1aac632850d02211e866268c31017601dc35986cf1822012404b813f0cba05b2386c20f054623941398f1b01c6313c80886010bea1c34197870f83a60af2386cc310c7618042fa816518ca1c3450982bd03920c8c0e68f0b0cdd1c36284850b0e133e6408847078f121a9e34f80a084e70a8c808820f11ca038c139870f0f561bec31d82c31fa2))) (q (q (ReplayFast.packedGroup 6 0x3462631cc650a62318a616d01705360c9c32081e106a206e405880ab1ef21a0434287a50f361aac36586f502e205ac5fe8c57049e083c108820918a52ff609f8165019a05040a1810d0cda33a46058c2d049e083c792466d8c7614042828fd71181078680b82a1053605940dc875f18b2340406681e119163de434087a50d5604342548cfc83c306e462c807117fa3cc4050842b1f9e33d20b3c1e1202e07840dc8167110a02c46288ca9019a30443368a2b0d5e2fd409f81410f36306c38e8f251ece327c33ac2f7063507860dc8167110a02c40f08c51195201c4066829f0cda2fd433a813f0282306c792820f1ece327c17b8fdd12e2320c0188179196e07ec37386e50f361e9c34286af0d92016c08684b902e13f760dc8c511952327c17b8ca70c820d3443b8a4905ea3df632c8a469ecf083c7cd82231946320c656c0311fba093a47bcf9d0de919d63368bf50372314444280b1015605ac2f686cd05ee1e2464f86f704123e6c107824f194519b60dc8c5100e2221405880ab028605ac2f686cd05ee1e2464f86930412083c01680828bdb033403888f7025507860dc80b30c820a841528c5b19e217b403880cd0cda04fc656816b069a1b2c3cd86750d0a1abc08684a703c2016c00983b106a60e9a0f0c03103c23232336c1b9054a316c03885ed014a02ac7be866d1a163fb4015802d006200cc5ff8c8d1a0e025c04c8971041e102c8078d09084a3cea442c1b9014a02ac1988f6705360c9c44282a518b601c46568f7d0bda19b46858fed005600b40198bff1a0e02642058d09084a3dcc02f4fed8372316c06681670c7e18ec02d86810f4a1aac08684a70a8e1482336cf7d0372316c066807102ce02cc055863b203a016c34087a50cda1aac009810d06a6129c1fa85211a1214b47f6501d814a02ac015802d00662ffc7c18d069fdb06e462d807100b61a0434287a50f3619b4365801302da0d5480e8d068bdb02c4055817502f617b27bec3b11fda342c7be8d071a1b0edc6864fed877234327bec1b918b6033403880b3014a3df408686ab0f4a1a34363901d02da14b423483f7081e3fb45ff501d814a02ac0a08143184e2ffc0248f83881e02627bec0b3094e3df2656c1b905360c9c1528c5b019a02cc09f8cad02da1b2c3cd86850d5e017c08683b1094e34341db8d071efb0d5c1d34cad8c8218fc0dc815b05360c9c1528c5b019a059c31d852d0a42129c08686ab0f4a1a0402f8d0d076214b405980a50a72342c1db8469081e341a47bc63b0d761ae43cd87a70d5e1b24086816d094e14b4290488586623d9c14d83270372190431f8c51195201c40668313062e221447b813f02b204ac07886bb0d72295465b879b0f4e1abc364810d096605b247bc1b918a20294055863f11ee05040a1816918362fd45348049013232dc2a3840f08c232b41db8a4a9ecf06e480b8c5100e2304435887890d3e3d9c0504c0f805a303a7b3cfcb1972059465483371efa328a791c5710bad303e0a180828d1f335410e8c9c83ab00cc02d41b9816602c4055863b0c0217d40b08163037240ac34781d5058232a465c8c6b206a40ec64f82a7041a083c011802702760fd409f8caf00ea303c19b902f194640747cd878917ea1a4c0414c0fa06a05ac51586cd1ece1e2460d86932032020c5fa41d59e4e07547c18f23181d3e0e03980751fdd303e3478fa920550756793868f2056058c0b08d0f18fa33440398f8301421a6434e87a50f361b1c3578c0f066a0cdc68081d519d13e0e0b1863b207d1a3e81581b902c6058431d868f1972343c793829f19a2340403981cf19323e0c81fd03f20833ba4691503f816602c421687e51a652b0e2d08d228d1f06e40b080b3016202ac31d8ac3195231ac7e590352076327c153820d041e008c013813b07ea04fc65780751e521e9c347808317ea3e6c651903d866e3cea81dc1b9206a40e67e580731f0140d6016802f17ea406460d4fcb8c763f2a561cac31e4710bc3f48f229987331414f8cc2a0670cdc12a4f519a120a7c67a4ac3a0662b0c0e9863b1ea12b0e81581612066409c14f8f27206a2b0a81bcee91a1140d60398f82a0673c9c815812101c6058403a90330b42331414f8cc3039e3e0c6425033853640ac0b09033206a16246888c9d053e073c6825035816602c40e585d702fe3272819c0751f0540ae0dc812101c630dc7938c391f9e31142d087e918953eb629a845a8fd302cc05887e58afa175a0dcc16301621fa43f28c49204206e481580a10d3a1e6c36e8945816202ac79e81bb1f5a30e20dcc1610fca310c61987e90c0217d40dc82c10242038c320834d187a0cdc3ea8944a06302c40558f3d03763eb463650179f4e1db437081bb001a00144a147e58fd2058c05880ab0fca3e9c3b686e11e7a06ec7d68cd09f4f1a243598fa68fcb1fa405980b10fca1e2434f86df037606fc00585710142175c7c5c42f1e451f9680b87e902c218042fa81b90582048407180b3016240c480e90330fca174c5188c7f0b663a7c7c581bea06702cc0588657203540c636686b1202e1fa40b086010bea06e416080b3016218ec50a902f0cae303c80dc5d318fd405e3f481610c0217d40dc82c102c602ac31d901b18ee343c02c86810d0a1a1c3d2879b0f121aac365901d0216044450a80c70a0a405a817c63b142a) (ReplayFast.packedGroup 6 0x1c7637883388dcf3044792450b841a06044388c98863b401c1238acd200e134c7c180710c763ba41208245047602d46648ce1195e05ec2e68571037a19b436e850b0f3629e4373871d03f6093418e502182f64076369866c86730ce412a501b99c2332418886410c7a02f463c834d180608bc7e5c21318c53e56320863d00f6082410680b703023f2a7c1c12702523e0c80d82471f2a343a80dcc4900da3e54687832f06560a6c1988a2b18f93e0e7c1901b048e2b3280dd01b087a174a80dcf8309a604a4093806d1e4a3424123832f06560a6c1988a2b18f13e5603882f719a201ec4b782411f2a083465c8d2302ea406c8048d28a03710943368fed8ae23f7622085d69faf091c2e94f8389a601c417b81b900f625bc120820d02ea3e548048f829f9702f41194f9580f6090410680270c7610f41fa4f839a3a32bc22084270bae3dfe2b8866c9ecf10dc7b0c2410ba521c6050803110e10b3e6688bf7199a134c1678cc89e7f312c68880cd05ee04c279bcc43188a3cc62f683e89587195c56146a38d4602824b4c2f712d13c9662484d318893a7e625842d188934667f7842d19a92b3631d8d0f1dd2134c68441b99fde134c668406d80da07640dc4a7581c63fd463343e98b420fa23f4c63b0cae134c48c45bd9f3a1cf20dcc06d0b7a06e466d87e9032906e603685bd0372305c3f48cec92d316843298a748bdb0bdc007801102620f8410041b9837201b47938f1b01421a7c3c4871f0d3a1e6c35781b90b7a315c0368f27197e0bdc320863d0fd233b4638896919d230f4066810b0bda0a7c09f8141028633646108bfb039e08ac79249699e4e32fc17b8657063a0cd40ee8cd88b7b01b43f485bd00da065463b8acd00da3c9c0ca85bd0372190463f8c4d18da0d3417b8a430b4225a266fc211049d2b3603685bd032a0ce463b49698c763dfa339c65f16e116f603680b30162174c0ca85bd066e0cf44b445bd80da02cc05885d3032a19041a68cdf0ce63c9c0dc8f1b0c7618f456685bd18ce33547df8c631476290c1178f3b1e660f7c69582cf1a4916f60dc806d1e4e3c6c2de4acd837201b47938f1b1a2216f679d85b78b6e16f4566467380da3c9c3398cc50422408a339c24d016602c42e9806d1e4e06e468c8a43117a3efc0e486729a33093405980b10ba601b47938d19149216d466a821103a6327268cc0b30162174c0dc806d1e4e3c6c7df81f91d3e1a640e987a51e3a321266fc64100da02cc05885d3032a0d3479381b90c76337c68c8ad11552291456481f918a633140948127063228ac61c4d199e4e0cdc19e8cc5204a33c266fc06d1e4e02cc05885d3032a19041a681b919be3c6c7c38ad1148a2b242e18fbf1a21337e19b8d1119be10b48134cdf837201b47938f1b1e7132de34c80a098c70cdc17b893a988305ec3364c0f9e6e0952516c337155925163408a2c8ca3195c17b833b06390c6e2d08a5e80db0c6c03681b9016202ac6188c37189201c437c90210ca230e410680270cda02cc2fa85ff0ae2221625883ae8cdb3d040de465180da02cc058902d00da0c6c62481b9186218ec7e78c4509a617062d08650863701b40b28c4318660c6c19a8c41066e07bc61e431b80da30dc37c81b9186201c40b28c430c0217d416080b3016218ec18d81bd0ae217042eb8c3d18963ba4622842d01421a6434d87a50f4e1a34372866d18720bdc2d082008b831be40dc8c3100e2310c320824b069a22f43428c4b0b82221237cc0b1015605d40bd820d18710c6e0368165188606e46188c37063601c430085f5058202cc05886410dc21b643b687a50d421bc437c900f069a095445e8e9f20591be603681b9186201c461b816518861b843b686a101421b743cd871d0dce1a5405980b10cda30e40bd82f7063a08042e1902c8cdb06e46188071186602c405582091f36083c6078bea863701c405980b1015618ec4a286e10dba1db43cd86a10e3a028418d82f71872083401383f5188a10b481644498c7610b47bf406d80da112437c866c985b083c104466d8cda01b463b4c1b8b423312442c0a10d321a743d2879b0de21b7412a81bd0b6615c4339466d80da11240dc8c4d110a06e462680b3016219b41508c75068a406c5fec5b10cdd28b61d483b100b91e463d487910bd12216224806d064e0a6c33646f983723134152866d98221ac43c486df206111260368c6a83c318ec8178313062e298a0b3c63b13d62ab418c8a3a80db06e4442816702ca0784628806d19721124336829b064e097c7e58f3f027e05040a18c1b1e4a2fd2342c0b30162174a336c88502ce07840b28cb91f9601b40dc8f9518a111260b380b30162174c33741e183c230b433686cb0d9a1e6c3c486850d5e1b7434f86f700b2000c08684a7016602c402f83b108923d847d585bb8ae20eb2224c02d000a000401580b3016228b412a80a1037a04fc2dd85d3089119b60f0816502e205ac09f866d0d561ac43d287890d021bc434f86df00b200ac0008005005a00cc5168ce90a6a1be2516c0b3014a02c4055824f04aa02840de820f0b76025c2e98c0c8df302940558bfb19be3e0c672466d82d604fc0b88c2d202e0a6c193864103c20d440b281b9014a02ac6318071019a050c5fe810d0dea1be4336879b0eda302c64c86850d42012c04c805900be02840198447145a)) (q (ReplayFast.packedGroup 6 0x14cc65e450b8c763ba434f87890ed61a6c3d387310846049437487f70a1614ce32b85330a21142e21180b5015e0494038850a8fef1a6c3d387310d72108c05480af024a01c47a3868f07c60bdc1fb83f907f604bc68d8c0d027e013404c450b8a16348c1f48cd08a2b195c28a46e98d321e94340904883ff16cc5ba4125a0aa1ba409281ff04861f940ca41ff8dd241540ff863b1dd2401c5fe41258dd218ec092806d20aa149c09080570c8218fc3fb8f751d86030c08e8ec900ee1ec40ad81270f591fde82a86e9046e174c036863b024a149c3fb81ff17fb407c83046e98dd2419c8378bfca0e31b1c0b8506fa0ce41b603686010bea41ae11c832b065e41a61a282bca0cf1ba42d881ff0c764184832cee9203d1ba682a81ff0e1a3f5c3745063a0161c323dbc7b70cb21ed2374c12503fe415431d806d0a56149c29684a700e232a463b8ee91ec234246218cc520c20f7c066817b021a1aac35887a50f121b1c374816d024e0802830c1250c7601b482a852b094e07fc038905f98864176066905b81423e3408650598c76415e03e83f4a0ab10fc092503f854a409e2d089dc9d9308dc05b4c03980e0c7466641ff8c763ba40ff4a518852401c7a3485f876a11523fbc07d0c760fd41ac83f30c7a08dc43880b701763b220ffc7f705ee0494038806d0c7640fc211852b0a4e129c29681ff188a033408686ab0d5e1e943cd86c70d7604ac3f88c7902e2050c19b8c0319c201dc11b90268fe331143738cae83ff04943fb903f0c7601b421185270a5a0bdc038842d084a0f5c1ef8a510fe2217c803904f1a561aac35884630f4a1e2463f8a71016e1b1c374823702e207fc1268cec90bf108c18886010bea217c7bd8c4b197a0a9416089dc90bf0c4432086010bea0b043f7885ea0a70cdc521505180be412e7f18170a07f1fdc092807100da18ec050869d0f361abc8258969087e40fc622504b80e2028434e879b0d5e049421f904f200e412a827c63b00da10fc29584a718964136066810ca09718ec092806d087e14ac25387f700e2028434e879b0d5e410c0bd8339203a312a19cc07106714126003805ca08f110c80350458886174a811c435088634aa3fbc63b1dd204947cd90230fee346403d896f1d3e1b9c7c747f7824a01c4036863b01421a743cd86af0fee3c9c21f902ba07e30e23fbd023024a406c815812500e2028434e879b0d5e1fdc821c06d0c7610fc61b903f8a5640be06684a702191fde03d80a10d3a1e6c35786990f4a1bc4188806d0c7618042fa902f016a14ac25382c1207640fc105820f049e09443f785b30b6a1fda81fc69d0f361b7434c87a50d02009c0ba8181037a06ec2b882a51e1a30d41d88f82a077403c0888c3ca05f01b431f863b087e149c7ca8546a05b05d4336502b80f604940368235204f18fc31d843f0a4e02dc0618546a03701c4036863b193e10fc80d8c38a04b10d42955023824a3e6c18886010bea3354692807b12de32f481183df0582312c3f780cd054a31fc4ee81271455408e66a807b12de32f4038806d0c7610fc625901b8a56033415284a715811a3e34e879b0dba335403d896f197a1a3c0bb81bb054a312a7cdc4431f36401e12287e49f37110c7b08c9f0e3b30e4373c2a5202d176631d84430a56129c0388f61193e30e419cc0cd054a2b02092c63b1dd2049218ec2351f35049618e83391a66348c216807100da049468785d91972090c37345d9863a0ce42ec8cd10cde01c40368239065e0a6c7f545d980e201b403d896f047e32e4106832f02ea0a6c7a54125863a0ce469981251e4e25a46684125863a0ce4699842d00e2028434d87a70dca32e40928cd10b420bdc0bd8200824b0ce418e8d33085a01c4050812519d217641ed4651863216e40df43db81421a643d2871c824b01ec34d87a70ce21a643d2868d067201c411a8f9b04120834605820f02ea00b4328808307b604940094f838062017268ec29b065d21c603e88709a230d6405d842090e310c406180b68e1b048c6884651805a021a19cc63b1dd2134c3868d1d063a134c692833919923e2c03880a109a61a7c3c4871f0ca10ce618e8f8b00e21c34269823519c2028434c87a50d02349411f8d090cae0ce43fb85711d76344c019805d076e34823fbc0a10d421db43c585d90b951c3619c831d09a634947c5807100da1c3443887f71a121b9e197829b01421a743cd86af0dcd1fde66482f70cae1fdc05b80c3203521c621983388e1b0c742698f8b00e21c344a24339863a134c7c580711f06028434f87890e3e0ce466488711a3b404468443399f1601c468e80a10d321e943788d25047e08d46848ce10bb60ce27c1c4d3063a3e2c038806d200e251466480a10d3a1e6c35790231f063422811cd2505ee195c68e863f0a8631e429a8a68928b01ec4b7820d195e009c0ba81811922028401886990cda1e942b88944a00f134c18e8f8b00e201b43868cc901421a7434f879b0f121abc38f8871159a3e0e197829b0dcd21c62698d2509a619463288c788e1b02bc18e84d31f1601c4036896f041a32bc0ba80a10d3a1e6c36e81bb05360cbc79282a51a110c7631d8ee9063a3e0c0388d2310e210dc8038245048232e4668817b20460f7c3865023886e4072803d00910e30c7469180711a52109480380b5048a090465c902119a1) (ReplayFast.packedGroup 6 0x33e0678423085210947a38a511fae10a42128f470846049431d86010bea174c1208fef1dd2342465782c1188a0bdc15289d6889f18ec47140cf86a6033c33780cf024a01c4036863b08a614cc2f68f27198e028434e879b0d5e113c2ed86a114c20c6c17b902a889f033c2f68f2700e204942298cc701421a6c3d387310dca1ae434c87a50d02048431d844e8bdb033c229812500e217b43868ca9198e176c761807b0ae23ce4336820f132117b603880a10d321e943788453024a18ec2f685db16ea29845b7c31504a917b62f6807b019e01c405086990f4a1a042298f47197a001c02e83b91a61001e03880a10d361e9c39886b9024a00ac0038003000a00b41f1812d18f630341fb813f041e027a2f6c0cf00e2028434e879b0d5e1a6c3d387310dca1ae431d812508a63ba4299806d0bda14ac821904f2036129c19c8f368a67114c067812516de3c9c2998cc78c761c3466285db1dd234b2299c07101421a7c3c4876b0d361e9c39886e50d721a643d286811e4e033c09281210c7610fc18d8533089d2dbe31d8125019e114c77480b5015e01c4663870d1a12176c5b78f390b42083c1048cc4998f0494067843f016a02bc2f6820d041205d41078c7b197a1a8465c4c7b80e2028434e879b0dba049479d81bb053607822f6c07101421a6c3d387310dca1ae434c87a50d02033c09281210c760c6c350844f9e8e33547df85ed199e298422783e28d4318ec2ed865716e9114e1a980cf024a01c431d8cdb19da31ec774807b12de33840508ca30d3a1e6c3578cc70a1633a432b81ff08a5142e036863b0a56129c81d445380e20284350876d0f161a7c3c4876b0d361e9c39886990f4a1a0409286570a22172c22984510a15331e1a9807b12de328c09280710c7602d421f820d19d205d432b81ff0cd9033e06784411fad033e0678a5d8882401a067c44100e2033c6548f6101a3408466240cf8b620494038863b01421a6c3d386b9198e0bdc52f8a6302620344067857b14ba154430e87918aea1e443bf4cc788823d84369857b07620ed41d48357198d3b0e2ed8b6c9d3f01c41a980a10d361e9c35c81f7024a3cd409880cd18791b4e0388c9f0da61fda696cd090b422dba667c12500e234b263dc63b1e6a33b452f8a63183716d45304b6d8c762dd45b785bf16d92dc666d8c0319d92b0e21f844115862dc44a2831b180718ec17b865714c52dc622084331a552b0e2198ccc8d1f129c8268c38863718ec6688d331dd20bdc18d8d228b8327cc0b8435383b201b430085f520d618ec347835308463dec832435386a61a3c685807100da18ec2e08d0f086a2dc22e0c3530d1e342c061812500da18ec5618f7b0e1a3ba46848bfd016e08d42e04bfd8c7601ec60d881495870d4c34789458866342a347c12500da18ec30085f50d1e108c4a285271ef614b477482c11d3e07845618f8f054a28542e18a129587413c3558c7f0f4a41c24a2c63b128a3e2c699842d208125162118f7a8d1f01c434780a10d3a1e6c35790430d1e10fc038806d024a028434c87a50d8e18ec293852d0a56129c30085f506720b0461981e102e11a3e1a9812500da18ec5fe8f7b0d1e32e46598cbd0cae030c531881b016e0bdc7de468f80e20d4c5fe8f7b01421a7c3c4876b0d361e9c39886990f4a1a04092863b1dd21a3c4a282f714be2b0c53149458c763ba4038806d18f6300c7f78235128931ee6948cd101861ba2601c12500da18ec32b881b0a2214b460180b7046a333463d83b108dd31ee296812500e241241f183f708d9300e09086410c7e030c05d8c0318f6056c3f4c1430fd11a3e03880a10d361e9c39886e50d72049431d8d2b0d1e3d1c06182f702f617b41f187ed025e07ec1fb8081027e083c04e8c0c97fb0d4c09280710c76110405086990f4a1a042198d291a56195c53182f7199a08747bc8c9496e314ac253905e8a2b1e9c398435386a61114036863f0c76145458cc5470a4d1ba603d8235016d145621f83528a1741241f14353824a01c431d850b16321ba46548ee91a123dec38680a10d321a6c3d287a70d021cc428a8353002241241d88b70963318ec213842520811ba6285812500e23dec050869f0f121dac5fe863b1dd201c4050869b0f4e1cc409286e907723b0c58c82f714c6333c6984b198d3e1e243b5869b0f4e1cc4092807116321a3a761c3b100e20d4c0088b719efe0ea2374c69b0f4e1ae434c87a50d02049403886e916e20bdc696c13100060172667c3e91d852dc631d8ee90d3e1e243b5869b0f4e1cc409280710d1e34b432b85110a5e333c11a894507c611445ba41ff83fe2dc23fbc0a10d321e94340805d000a19b2285c12500e218ec05780b50846142c6878ee90882342438680a10d321a6c3d287a70d1a1cc428a80070fee17062e08cc48fef0c741048bff041e0fec043451587d20f8c66283fb063a2ffa285c423024a01c431d844101421a6c34f87a70f121cc43b58ee90a161fdc28a8b1905ee0fa45318ec38cae348a58cc4450c7e18ec31e8d2d0cae144422683e316323fbc18e841c9a5b348c66883e3063a0fec6054515824a1104211807101421fdc34f87890ed63b0c28583b907621a743cd86dd06a6004428a84a7075615c40de45158846145469647f78d361e9c37286b900e23d1c34785ed0fed3b0e2118bfd9972)))) (q (q (q (ReplayFast.packedGroup 6 0x3114288c2a502250be630085f50582017400380e30c820f7c17c43f388820fd4802824107e6327c81a903919710fce22083f500f201b431d813d200a0904012871d0fda14441f947ed8bea17fc442451182f601cc2b88f7f1f5610ac3708c490eda0a947d343f5800e31443738c3087e71b9c62240cf9f9a307202ec00701c618ec1a980cf0e1a01742d0903680bb033c02e82351989033e1a9806d0c7e18ec31e80cf0a223c9c11b81ff0fda2644222807d07e60fd46888ec88a2318ec7748353019e001c071806d0c7618042fa8a2b00f23d5409e81ff058204fc01280c701a608d4288852b094e28b452885a1195e3114614817b054a00bc690810f0d561ac43d287890d4a1b7c07281c1091e15c46898a5f87860ea2528c945199128b66258cd5197a0a947a688e28a2308d431d807900da04f4063800701c628b44a28fef0a2232bc622817b0cae0a9408586b10f121b7c51885b30381251631d807900da04f4063800701c601d421685a1193e251461c4a2d8c7601e4036813d018e335469988e300e63e2c7cc4a2b80da264403d82350412098405b41ff8c8218fc31d81fe9323001c53a40cf83b2033a438cc39145631b23f6c00701c601b46308c6710e23fd2067c0070fda02d4057835300da18ec067843318c11fb60ec8353016a02bc036863b0fda033e09e8023018e083477480ce928b0a947c440cf8846001c07180cf00e6028434e879b0d5e238c2d08caf0da63112471cc4b0da632f2067c423016a02bc0678c9f187201d415280a11f1a3f9a3f6c423016a02bc00380e30c76319c7748ff518be087418e820900ea313c5f6820f014200c41fd8fb5010d1cc62d08c388da70a9408541ff80f23d5409e80d303fe02da1a9c4411ef507fe05d815e824b10dc7bd405d800e01b431d8c5b198a01e402e40cf800e01b431d8c5f199201767cb813c800f0d4c02e866f000e01742118fd680bb001c1a981250c8218ec02e80cf07d207fc17b8a5f14c6170c1a68c7f0d430cdc51d41ff800e033c31d9064819f033c0ff8245201107fe067805d000e108c036863b0d4240a46548d0f0a56129c62180cd021a1aac35887a50f121a0436f80591f5600cc2b881fe8d430d4c35040cf80ba001c21180cf024a18ec30085f51a16401c17b8cb3188e0a9416089d68d43049432086010bea0d34347c2c102cf07840b3405d800e0d4c09286410c7618042fa805d07d2114c2168d1900f625bc1a684491dd20b046848533866e059a288c63b2081114e320863b0c0217d43868cd500f625bc1a68c7f066e059c444844f85ba0ae21f4cc1719d901760038011198a3fbc2158f9b19a100462118f60800f0d4c003866f000e033c008900b14ba32ca008c01100da001c123832f053601c47f54011800e091c22780cf201601b4197829b06560cc4666807b12de23941068cb3041e05d47b74007889e033c09280710c76028434d87a70d721b94398805d000e114c685870d1dd234245fe85a107d20f9c007801107ee04b40fe813f041e084c5ff80bd0139114e038863b05ee1fb4098812f08a6003406580cd027e07ec107821304223f3c79b8c2f181a327402786a088a718ec5318a5f183634aa003c0cf00e2001c79380a10d3a1e6c3578125199a2b0c347831b878e16041d642f983c20d340b3405d819e01c4227800701421a6c3d386e50d72091417c831b00ba342a18dc245019e0494038863b05ee1fb4098812f001a032c09f81fb041e084c10890091856301c64a9007009e02a404b42f9848a3c9c666805d886e1f92003c0cf089e0494038863b08a6028434c869b0d3a1e943d3879b0de21ae439886dd000e01746858ca90e1a3ba46848fab07d215c41aa81ff9d76341a02ec1250c760bdc52f8fcf00ba3f8465e405d80e2049417b863b14c63eac4c88f3e800f033c03880a10d321e943408353024a01b431d80071a1625146548cc51dd23e5468480a703fe3aec68380331a1a01720ffc0a10d361e9c39885710cda0f1c17c4007819e01c422980a10d3e1e243b5869d0f361abc1a9812500da001c65e8c9f208632cc2198cb91f2a195c2998510800f033c038845301421a643d286f1089e049431d88e3063601ec3698571000e07fc4c8c63b0b7e16e45b78a5e800f113c03880a10d321e943408f47000e3aec02e8d1b076e34c218dc453089e0d4c09286410c76335480d831b0cae0d345168c6c91c718ec6668d2b0da615c47e18b6c8da701ec05086990f4a1bc47ec866d053605d40f0820b041e093a350c0bd012d16c6105820f1e71114e038844108a61a842d89021195116c603880a10d361e9c37286b90882113c092863b05ee1fb4098812f001a04fc0fd820f0426084480e85b08d43033c03884530882408465945ed9ec23312229c45308823d847f78c9f0da60ec403880a10d361e9c3988441024a174c2e680a71efe0be6235801105f116c65fa8fc11905142e1fb846a88a7113c0678cb3199a342c03d8241041a08240ba820f18f5113e1a9844f0cde113c18880cf06a633942d89062889f033c1a98ce5024a01c466d845319da028434d869d0d3e1e9c3cd87890d721b9439886af0ed6113c2858f271e6232fa285c43319b633b4092806d1946142c6748b710cae32fc2888f950a6714b40538433078e11ba229c353019e33947b38e9f197d) (ReplayFast.packedGroup 6 0xd3465f8c6d066e1a6c2868a4307be176234dc6010bea1a3a286c0710c0217d4093816f0d9a1e2434f80a107be0b0428641fb894e01c4320863f0c7a08bc0ad82cf05ee05ec34d893d0d722fbc109893f03f60f7c79546b985ee24f419b8c631486084c1ef833917d51a6e17b8007179631c45fd814311c223c410a8335190e079c66c42cf80e218ec65f8bf718da050c19b816f11fa23e436683df0e0d017632081b9069a01c435087ed059e0bdc47a88eb09a631f419b8a4307be028434d869f0f4e1e2435c86e50e3e017433a8211053a32640f38d0091eb23cc67442cf80fe19041a684450c0217d465f8c6d059e0b0429947ed8c8218fc31e822f02b61fb417b88f5127a134c63e8fcb181524f631d8a3b127a0cdc1098bee91eb18ec6388bfb19d2050c26988f48fdb18ec65f8bf718da33440a1833709a623e2350c0070c762f1c5e58bbb1d7e0bdc35043538fda327c17b81b91946190431f863b069a31ac19b8a3b09a60d4c65c48f389a623ae0f988718c8218042fa82b90692059a3f6c1b910e2190431f863b069a1fb41a9812f817201c444482f702f623a434d87a70d721b940fd820f1f6204fc097812b019a3c92474c8e3202634a2471c4250141222631f85430c7632fc6368cd1199a221619b84d30a6a2a823f6c64103720d3431f863b0c7a10740ad83530c8218f4117863f0c76150c44282f70fda134c47a8a4f14b628ec49e808102d22fba442c63f0a8632fc5fb8c6d19a233341fd83370a6a2a2a438c007178e0bdc31f863b0cf20d4e2218b18837306e405580b1014a02cc1a98c5f00ea1a1453a8c67043a0c74104842d189e2fb4107803703fe001c5dc83f707fa0fec62e8c61079e11aa1a9c353000e01b21a9c00706a607c45ec435390e2190431f86010bea0b041a9821d063a056c0f88071000e18ec5e18bb717ca2eec5df8baf054a10b401b814311d63edc1ee88e886a718042fa82c110e20d4a3f4c0070c8218fc5f28ebf17c22eec6018bc7063a056c3f48bae8263134c601813090e31a140dc47f1854a3f623f6cc0b18fa34a40a183fb11e519e631f8543000e18ec75f8be117ba2eec29a8a5a86a707c41a945b185ee409a1a9c007178e0bdc2d841b9800e06e40f88bb8837301c433c81b900f608d4104820f063a087439881f1000e0d4c5ec473181861b4e21980b686a7001c5f2842d06a51ac606186ab886a02da33cc1b9088208d42e94353800e2f745df8baf006e0fec0ffcf77010d06e600386010bea0b041a98a75037219e45e98d0919521c3462185a103fe033431d8a13159a10fc29584a71e9a044a33cc6010bea0b0431d82f70cf232bc6228d2502f6033415289e313ba195c2df8d23038210fc29586e1094e1db435981128cf318042fa82c10d5619e4152896918951aae17b863b13ae27741ef84d307ea168465e8d33087e14ac25383388cf325a465e45b1800e2f0c5db903f17c906e61a98a750c0217d416080070c762f1c6628c9f1872335406682a5037210fc29584a702261ac43c486df03c63214229c177037506e631d8cd10372195c50a41ff854207b467841319a6618fc09841e184ba02da098c5431a5618ec17b8c0314b614d463f406d83e22f4a02ec1fb001a05ec0988caf09a632e2003cfcf00ba07840368243065e0ab41958641000e0d4431d807900da04f40638f55027e01747fb8243065e0a6c19583311e4e07fc43880a9084601cc7ad80a1182600bc33c400780ba07840368243065e0a6c793800713223c6c61882f91f51112653990691ff907860f0805d0cde11242118fd700b9112602e8449202218ec03c806d027a031c0118f55027e0174195832f041a0cc414d887100e6028434c869d0f4a1e6c36386af02d6042c619444983c20174188800718ae317c6288449085a10948318c608893001c62f807500ba01b40508fd30d3a2644629879b048e1b747e3832e83c341b402ec63b00ba078481b42f98846401a0f0c05d000e310c62d863b00f201b409e80d3184e3f3434087a50d561a6403a80c701420434211842b094e14ac68740cf8bb6115a02ec63b1dd20be40f08f27132218ec03c806d027a034c02e800701c60fcc02b8641019e3d1c6148cc9005e01cc33c80a10b860d342248337022e223a067c2f903c23c9c4c8863b00f201b409e80d300ba001c07183f300ae190403a80cf014210b41ef834d18fe045c19b8888819f001c0718f270d321e9434084530b42033a229c6990f4a1a047e68c2e83c31fc417c805d0b6218042fa82c1000e038c39881f703c20fa421683df08a5078615380750c7601e4036813d018e028434c869d0f4a1e6c34086af11c61b4c0f0903500b1078603a80a10d3a1e6c36e86990f4a1bc4346820f000e038c1288f3b0b66078433681bf07ba00140bb82a5010e30d41118bea8da730f43698ca28e6318ec03c806d027a031c4a28a2c8b63001c633899118ae317c6288075085a01ec00380e301421a743cd86dd18620a947ec81bb0b6605d42d8471d866e05aa1fac73118950fce6708cbf0b4233b217cc441200e11041fa807900da18ec09e90050482031c1f9852b094e1c7464f8c37195e01cc08686b10f121a7c17c80a08e3b11042e684410c7601b41f9852b094e0fd403c813d200a090406385710e3a3eac039817b0dc23dfc3b686b305f2)) (q (ReplayFast.packedGroup 6 0xf740b18a150cae2f82089c075000e08ec0928bdd084a028434e879b0dba044c0e0817502f608345e3411384763fb202ec00700ba044c0ef8bb883730844645412f846e15f42e7411380ba044c00381df17a5044e32081b9069a0174793812f19c231e4664833705ee29245218353208e044c69241fb83a208aa097c05d037219041a681df1e4e001c5e586a1208e04ba0dcc05d000e088c02e800703f606e402e81d71e4e001c5f28969178d06e602e8237208a017400381b90447075c5e941b980ba001c0dc81fb83ae2f620dcc05d0372075c3f441b980ba3c9c09281d7000e2f1c17b867880bb01746288c5f00ea06e462d8c5701c6313419b81fb044629d4633807b085a028434c87a50de23cec819820f0b6640b41054223888615ec2e641fb8372017462b8c4d18b60cdc320834d18a2317c03a86010bea319480a80a10d321a743d2879b0de21b740fd82b918b20a7481989d113f21f5c3fd8fd90ca202d42b885cd18cd07ee00381f3177103460238eb880bb01740dc8cdb1a12001c5e980710c7631dc068870d203e028434c87a50d8e1bc40fd833919e20cf412a85db1a160f4c1118ec08673001c46c41fb98ee01c466d8ca9203e028434c87a50de21c34320834d1a12001c5e9863b1a1e134c0f581f3191a33c40bb833d0cda09542d98aa681a3336c63b8641069a32a40688cf1067a0ce4687844303f605ec2f6433980e218ec21584d31e761fe451d8aa7041e07e47558cc481a332a40038bd301a2079c646817703f7110c31d85d30b9a02c42b8852b037a129c62186e1019a1db4359810c81a301c4687842b03f63d9c21b80d083f731dc66d8d0f09a619041a6863f0c76342c2a18535067e2a82098c0a10bb6303a02ec339037201c432086010bea0d3402e80ab016204c46578ce11a4a31e419b82c1188a22f415289d113f20bdc2e185b5199230b47c3413180ba02c4055864103720d3419c80070c0217d41608131041207ec6358c71177631fc61982a507d20ccc0f98c7483f7083c30085f50582059c03881fb066e22f41ef8f3a83f718042fa82c1194633b4807833b07d104c630085f5058219041a6813103f631ac6368c7f18660a942d841fb82ce01c419b88bd07be0fd4050869f0f121c7c0fd85a10a1a327a0fdccbd19aa0a9433a413187e63cd47e8405d8c8206e41a6833900e218ec02e8ce11a4a31e419b813103f6348c1ed852704461b343c4869f0dee02842db903287b7108c1ed41fb98f23494038863b1f16195c0508aad14921a6409387a50d8e05bc2988d208263338463c83371a4a19041a68cc905ee290c52481138b6a291202ec64103720d3419c805d022604c40fd8511066631d40038fd48a2331fc63586010bea0b04619850d854a0fa632989f883f701c431d833703f632f47c7843f0a4e3d5c11141fb866e01c431d81fb085a028434c87a50d8e0f6c111852687b701ec05a8209041e3cea0fdc33700e218ec0fd85270a56129c11186cb0f361abc62580cd0a21088e296817083f701ec05a90230412083c79941318c8206e41a683390262088c1f483db03f632e21f4c8f318f90f6e05c8641069a0fa4038842d01421a643d286c70c820d340fd833707b605c42968eb287b710b40388d290bb60f6a1f4c0711a663e2c26980a110e214cc34e829b0f361b740f381bb02ee3272111c0070c762f945dd8ebf17c20cdc32b8aac826319041a6863f02b6088c320834d0c0217d40988c7c84470cdc11181fb1816050c3298902844718ec6998c0d09a6050c47c41138c820d3431d8ca307d207ec674850d087e14ac2538223187a403c06689670225088e03d817502ee082c1118c868a1b18ec16780b50a56129c2ec42cf80f6190431e8f63041107ee30085f50263134c347405d8c8206e41a6833904921c1c02e812f026201dc05c843f016d04c60dc83390c820d34383863f0c7a08bc0ad81310dca017432081b9069a18ec16784350a4e14ac29681fa859f18fc02e863b087e2c62098cc6d17ee0cdc0a182cf0cba240a097c00717ca2f1c5dd85a105ee414a02ec1b9067219041a6850d0d4204bc02e86b8825f1fb4350812f026232e2383ccbf12d233b219cc339048201ec104820f037201c43838ce118f20cdc0088f3a8e0f06e419c82411fe618f4320807b048208241068181046605d41078071000e00443838443016e02e43f78bca8e0f19041a680710c7e18ec38387ef017202dc21b8543111232cc63588851971222603888e90d3a1e6c36e8fed03791fbe003903d17751c1e003863f0c762f2c6388ce90172134c05b84370a86339429a8aa114b60c545b543398d0a0ce2372cc6b1f962fd235cc8f31971143632081b9069a327c02e8888867306e419c850c8d37109c050450d99920bdc67086410c760d3463c833714920d4c22185270a5a05c436687890dee196c81943538c7628ec524863f1a46140c2a08a3c86730d4c21b81b900e2190431d834d0672327c6518c6b05ee0cdc5218a3b07be134c0508cb90d32149c3d2852d20e10ce632081b9069a0d4c21b80710c76017429584a70a1a0bdc0bd86e50d361c1c35c833918651c1e21b833714860f7c80e46e583720d4c02e8641069a10dc31d852b0a1a0bdc253869b0bb21ae630085f507be290c16087ee8bb30ce461e450d8c7610dc293852d0c82) (ReplayFast.packedGroup 6 0x7fe03781fe8db33b5425846d7884e3eb2095c0710255021e037808683fb01cc0fe412d80e204b2041c06f01050f9603a83e487c701d41f143e780ea0f9a042c06f010902260378088840301cc10046d58f521cd2366c79b0ead1b163cd86d68d531e6c35446c38f4a32da35cc7a50e5d1ade39187188d671c8c38246af8e461b12350c7710ec51a7e3b8874c8d3b1dc4396469b8ee21b0a34cc78d0f0d1a3e3c687368cf71e3439546798f1a1dda288c7ab0a2119d63d587808ce71eac3be46718e421dba32ac7210eb5194e39087428ca31c8439446398eda1e2a2f6c7890ed517a63c487588bb31e2438545c38f121b32009c7a7002516de3d387248b631e9c36a457d8f3217a22b7c7970bd114ce3ca85e88a231e3c2f440138ce2004a18dc433063511c603d8470840701ec101450d809e3bb2110c07b044113a60608eb287df01f41f7409f80ee027a04dc07701350a5e308829687e301f41f8420d80f60832103c07b040d082603d8208841701ec105449f8c1e127a271c63b09c5139631d84e489cf18ec27344e18c76138204cc0770131025e03b8096813b01dc04e44a58c1a15ba251c60f0949128630784a0893b183c24e44498c1e128a14ac61105290a6630882988527184414943f58c1618e21f9c0791d4504de03c8136826b01e409a413b80f204ea1f4c63b09d100ee1ea803a87c30d7c76943df800e2f621edc007179d0cfe0038bca863b001c5e142f9800e2efa167c007176d0a1e0038bb8849b001c5e942378dc607f211acf0b00b1087629c83b920a107ee38081b98f1a1bba0abc5a90c9d05560ab864d02a9059e2d6822a827b0cdc127412f8b5a105a089c2a51821038e333817080db1a6c21385350d321e94363873902e2093422c405d8542405a01dc0110c0217d4224801100760c9c036801100761d7c31d805d01c6284c0f88007176e2f3c1508bc281c701740718011047200ec19781650ebe3c942698cb91a0233441508ed080bb004401d875f04720cbc05581f1000e2edc5e78bc305420172050c7210e6500ee2fa860100760af2036c25f11c900ee0f6829b0076004411c834506560594003863b1d7e01b201dc03b002208e41a2832b02ca01d4050821d063a239410781ed000e2ee45dd8ebf177e2ebc06680370286020c096868d01631e9435b40a1802208e41a2832b015607b402ec00717862f1c2d0811317c900ee0088239068a0cac0b280b30c7630dc61886f918923c94215805d007601b63398aa680bb004411c8345065605946188f251866190431f863b063a056c5f5814311f2197c48c403b80ea0fd42eb85711e820702008c0070c8218042fa863d00ba048403682cf06920aec071803b17b234246708cf5188a3d4419989d100223c9c66481f903f60282008c03b18f200ec0368ce1059e32bc32083490c0217d402e82bb188a3d446848cf5066627e44e887d50242038c0588cc9054e083c7c885c300223492058cf3d03f23daa050c931125e0c5449c403b80ea017409086010bea0b3c15d80e300da19041a48287007631dc6788cdb014232a479381d1198a32342d082110e1a0be47c840a1867a0484621807501c618ec15089eb13a20f7c7c8820f03f20a9c662403b80ba01b4167828700ea048430085f50576038c32083490c7a059c1ef83dd00763c9c0e8822b025e06e478980b1046a028463a8c6918da0ccc14f82111261028609086010bea0aec0718641069204f480c80a0846b31c466c8cbf053e08d20dcc1210c0217d415d80e30c820d2406380d3046e028463a8c6918260ccc14f8f8481430cdc0508f3b053e06e4661423798e233646438c21053e08da097c075067d00ee02e806d050e07ac01d40a1866e3cec05089d10d3a07e43cd8c1d0d5e04ba1a9c06f042e00dc04142cf80ba01b4167800717b2076c65781e7192205dc6848c45054a06ec36c87a50de218042fa82c119c204840718641069a31e419b89d1049e07e410782a719910b3e0f98286807719041a686010bea0b0414380750242038c0b383df07c20f7419f803b016202941678c6b054a3d0481842cf827a40641a9833701423cec34c820f0f4a3ec4363813f02d504f6167813d066e2fc479d413d97f6321c65f8215006e07fa01dc33f00f218ec09e80c701a60f6c6358c6918260a940bb803b0376004c33d86e087b718ec03c813d01a63d5409f8353066e3d621a9cca31842321c807817712ce04ba19fcc33187a30d419b8f3b041e08441538c38850f01d409080e300f2001c32086010bea2f4c5e5834d17760a1c19b82a712de083c1608f3b07be14ca143c075000e2f2c5db8bbb066e0a1c5d980c9067e058c5f0842b01421a6434e87a50f361b1c35781710216043414d850102cd0cfe0038bb700ea18ec7aa813f02d61b2c366879b0f121abc34f810d0142129c211842b0a562f82143c007178e2f2c320863d2032034c5d7822f1e26084c0b1894b0caa2f82111c07511c614e47af8698825f0324085406d80ba0484036828703ae01b4793800717b22f1c09785a117c901b6003822300d90ce633481708447017430085f5058207c41114235866a08d211bc3351f0908d64e881f91261088e09080e300f2001c31d8bc317b22edc03a82a502262f9421685a1178e0a9c10e831d046a08341078bbf175e008c01b81ff1e26))) (q (q (ReplayFast.packedGroup 6 0x301c05780ad015601e43f184cf024e0cbc29587db0fce07e4407850910591f9e03d80791c4e386c14e8e288fc71ebc3f387e303f201f403c8c5910291f9e61384eb00fa01e462747e38fb202b4055807b065e1f0e7238dff054239922e9c7b9106a02bc05680ab00f61f34418832f1072174c404882a8f4b20d43e187a48fbb0c0c14947c38f5e301c3e1880d0cba20423e1c7c3060e1ebc05680ab065e0d2a3e1c4a70f721ebc05780ad0156007c03c87c30a461f7431381cb065e1f8c3ed87e70632309c09387c08fcf39cc70182a11cb11f8e3f188130a0a206a3f1c5010a1220823efc1f102391f763d783f48fb738cc6fd82a11c451f66056801f0b26072a3e1c7af094e0fd405780ab00fa01e42fc852907d11ee63dc87dd0cba1f9a3dcc8350fc61ebc3ed8c07181e1ee43e187e7024e133c05780ab00f601e43ec852b0a1238ac0fc87de8fb71ebc03e80790fb631662758c4f89ce17e41fa48358cb220d25b5c4610a8d202618c8b6a8adf15bc403c69f09211f8634f856e8f6b13f420e47b39ba637240a18d7e8f5f0bc43da87b3189e1f8417787ae8fc3097c18282c300ee01ec11782290c9216b42d581930cc21f844118829100e186c138854d05c61f4417f87010df619e4288856508e60d9c1b9849d1011315e2b18c538cf21c02628c26b05151ece3d98c4e981f0c1c6074c4f85de1ec2626c4f314251ece17782e30f660c1c3eb47b385e21ed4610801d05de005417180ff185607e43d94c4b9b9e050c6bb4c4984960c441a64c478a9a158a615c07b1856311c0a181451ba1311e615807700f635ec0a08da0988b19844114c3580fa01e42768c3498870f742d34c3d892630e61458c378d661d3a3ebc077003a005403c87d702a930d623e84e68f6b0bbc3da47ff8ffe197c41c4c3385ea301a38ac6990e2930c61798c06985b19e42b04c2b80ee01ec03c8d991c26051c6e34c298d321692613c81b06321f6a40ec6630cc22072610c6590f8120d63308834983b078c1a849f38c2227ca60dc1710cee1b2a60bc46f0839304e183834a981f01dc03c84f702b5200e332865910051e963d2881e981b19341a84c0b8fea19843f94c078c520fd2601c7c502152ffe23d849d096210fc52f418f831a063c304439980e617121adc35b08f60e642c7839294bf0d5c52f4bfd80ea10ac3614bfb81e60a625fbc52f0a25087e05d821f01352fd60b0813497e339ec1da8e8097df37a41da8de697db11041d64beb886611aa5f2c04500d52f863308659161d2f765ec8bdd0cb6197c5674bdd975619a45694bd98cc219643328ad086c7121425783630c112f4e2a68564979f0fec1fc8d829797132c32a868a978f0ee41da8e06978716841f246bd8d7a1a4c0424729807a1ca25dfc07b047e02da5dcc3b7091e2ee402d4bbb819203346b94bb99ffe03925dbc0d91e212ece2ac862f0c112ebe05480a70ba52dc60bc821103f92dbe21f83ac949f10e4527432582c208fc1924b6d8176026a5b5c1f90b6a39aa58cc239065d2b0e561835085db0bb414a4acd89e6290a561c6b10a8d2a9e2a585628ce719cc3b94a8b8a963f1253ac4f70a8129ce07b82e50529298e279849c94c3120c271410981a604d2081c109002e040a52dc47d0939294617983f4949f0d7c1d44a438a8e15041a886b106950e6e2f2856487230e4400d839a947b1acc1444a3b8c0a1292516c4ed08fa127a515c47b0941284e23d849e93e70c0c32749eb86060a524eec38b0949275e77f827293a318c42584991847e0caa4b7c5570aaa00a24b4c0fb052d259e078849e928b03840a54221847e088249fc26d060124f60c082069233097c1a448fd88ee135a47ac075085a1b0a479c07702b523c6026809891d7051c04148e989ee057a472c4eb09ea04dc00b809891c7010404c48e18b5a107a26ec4dd07e5236614f810a917b036409a4889890613ac28b84e0910b01c47a54871804a035406b83af0b0f160c2c386088ff7157430447f989f6193a3f7c36306c218223c2c78503791fb61ae83928fd310cc1d447d7820a13ec0ad47d588f612723d5c1771ef21e140dd47a984ea0a4a3d3c4270d851e9633388308f370d1c3274799805a0ed41ff879780b63ab40424795854238ba3c7ccf91eb91b860bd80731f5e3fa437046b184720594358478d82ca1dba3c5c10102120354149478988f63c223c3c57107511e060b680851f921b223bec2a118211dde22185d48ee30d5c1e183a68edf091c767476d8d521a423b5c961037d1d8e02f85bd08a91d7e1dc853900be1d6e7f1816c845b08b479e46e59f3a1aa47c986e500b51d6613682fa8eaf0ffc042474d89f2127a385c4750e151d0e21983a68e6f14e40b64735886611a2208c0a7014a0caa0a9c0bd02a6104404c4733804e0e52397c3b900bd1cb629884a902da27cc086472b8d863d72394c48f01c9175612385d48e4b04347fd812c8dc31b840dd472389f2193a390c183036d1c7e7ce805a8e331104292470d87721b72385c5110df508b636f85d9059908a6116864b04511c1e1ab83c3072d1c1639c84548df30cc419246f7817a103c04d46ef86ae0e5a11bc073042205e411b46e581ca12d408646e384a219a412746e185360cb21aec35d06b6182236ec5db0852115a15fc037042e1b7215bc2b70bf60afa36ec06f1f49) (ReplayFast.packedGroup 6 0x1dc0ae4eab9d56107a50cca19058a2ada7abc0e50ea205b27aac38b1ea30d641f84f4789f63d1a227c62f089d27b616382cb13d93d361ac8ec49e97012404b4f4781e2128a52dc4ed14b53d061c5849c9e7f18bc2ad860890df0b1c4374f3b8cd6247279bc2c5126d3cd631686089e67014c0278448900f0dbc3f188070ef12d3e23a8b4e9e63198c5be4f2b81be0a3275fcb110cba2be268ccd191d7d3c960298396987330e424b4f1b85de0d4278bc5510b7e15d2789c36f092d113e0e4844e9e17012c04f4f0984d60b1c1444d198cc6346277fc6591689247e331891e9de71acc1464eed84d60a3276acb970cba2dea769c04b01313b06629828c9c073b043328e029d9f1de43bd86b30d3e3b3c1464ed1835208aa767c5e709293b2605e80989d870dcc2b04ec19256197c4804ebf939e19744db4dd79b9a375c0a18d8c9d7310c41f84eb386be10e41f84911896e2442756c4f9080a10c424e847f08fa415a714c0a7015238a2719c3051c653aae82b843108410cb6059832c9d470b1c50e4e9f85ae0ada73ace750cbe19645554e75955a19945bb4e739cca196c32c8b469ccb2d243308b4a9cb7396c32d865d1661396e5a486671669396672c865f1a49396654c8665169526e64dc8e590cb619645c14e5993722e143308b86937319743338663175526d672c89b50cb626e272cc65d0cce2732723ce471573198c33286591571391e723865f0cd62e1a723cad30cba2ada688ce470cca3442723c9cf0cbe2652564c665159138ce12f8232890b121401447599dfe1d62717c4951c571a7c3bc4e29841a009c82b4e238f3e1bf4232828b1687179c2494b3b96762d0a5f7cbef1a752cee2dc8b3a9c3716d42df8b049c2716d42df8b7e9c0f16d42df8b3c909703844254adf8976131456f4e05890e1822701c65912052fc65f88d609bff17ac3274dfb8c162f726f3c2630465374e6e98a990cb62a526e9c65f0cd22d226e8c5b3168134ae4d6865b13512b4618a8a56956b2ad4334866b1a552ad6568865d0cb62ad2568cad10cce2ae26e4ca570cd228e26e3c36f1de52c26334866b136926364c6866713250a8e4bf865f05452c0e5818b0892ff25fc5644da185860fd21c7c2c718a106d61c781b50949366649380e1168d1e863d0865b0cb22e923d0c7a1175135766ae865b0cd2265a6aec9cd0cbe264a699c6590cc22732698cd231a5b196c33089ce9a572e1432f8ab4920f12fc26089069a5312fc2608afe82d305a40a44d258cb22a5a691c9cd0cb2272a690c0a7014a083401181349a37034c0834aef897e13042598aee84c30984119491f8cb2247a68cc6591371344e25f84c1133d344632c8996902713dc40940e7807a039a643c61d190d343e0378fae97ef109c5fb4871888221c23b7c0770edd322e01b8c8a9013183c40448e589ee2392475c03511d532f62128cbc9477058c51d4d0d82c63272646c035191929ce1818a729a1718ec09d80251ea602cc82b816100211ee618487b889bb058c26e41538092054a684c04b036d341e29b816c9a03110c12080b69003196c334880099eb0d9c53140e7891e039a678c2a108a533b630382bc99d302f404e4ce5842204f221ec43d04821742670c1650a4d336e0bd81c099b3013c0834cd589e6127a668c6230c32187c5d14ccf96062c1c2d98b0a960716e42da8b028edf02e43b74ccd877214e422d48e38172238a664c47d09c5331e0b18108998b18241ae8cc38ab600a265fc3570e8532f61aa83f907c532e62bd882c996f03047cf4471830e11c251dc43b09be149a2e7c309147517362e680b50b9d32ce0268096995f011c1e8806a9923051c64846c58d221b140ce4ca989f21122248c4770921328e36d81ba993f04fc5fa4c9d89be04da64cc29b0649325651683929923085c0414c8d828e02123b6c0350ed9322e10b808688b319fc22c4c878b7215d2642c6c320b61a0478b4c8389fe150263fc197051e31f662985668cef00b404386770d212ffe3188bfe8de716c43794c7b842e3ce263cc2ef01fd31de33e824e87bf08546ae403b80760f7a63ac591072d31c60388fb698db1bf41474c6b89f2284a634c5ad1dbd1db60a3876c98cf0a943844c65832e159a2b5c56b07291db6042876d01c9318e2d5864e98c318ac17083f484a323dc1284c5f838225840874c5d89e2193a51dc5ab036628ec1494c5b8c621fba62cc1770379313e08280ff187b13ec24e4c2788aa1c7e38f873c947b010405c806a914b006c01080271d4212820c2c185075120b622083a89057102c410c35907dd207e06a801904ee03fa40dc0a306b20144014481589be3baa407c80f0c1114fe22f853e90270c340ad88e91023034c788480f887a0d941f8480d90b6210c07088a4901311ec31886088fcf18ac16f83f48fc70dbc2f0c54d0ac1177e2ef85e118791f6e27b85428fb30db42b041238246091c2e747cf8c9619240ad81590092026a3e4c04d013d1f1e7228e4f0b42395a3e1c667103d1eee2a68563147a1dea3dcc07700f616ac0d982308f0b1e1402d45d38ba61ebc05680ab065e1ec43d2c7df069d174e3d787b90f4a174c3ec87bb07ea1f2405780ad0156189c3e385d7065e1f3c2df83191c0a39d41508e5a8f771ebc3ec8c0f015a02ac03d87db0f7607e419787c106321f0a3edc7af0fb2)) (q (ReplayFast.packedGroup 6 0x1ba627985470a8210d41e7846b09e641447e187950a8e3c046fa8d8f0a82147c21a83310a5a0fdc37481eb1be51ba637486931bef170c0b84df5881e238a374cc8b006e37dc04386e9042a37d27e1c4f320a2151c2a081f11f8541560a1803701093f0e1778435079e0d3c0b28fc308fa14aa3cac4f30a8e150421a83cf066214b40b886cb0d8e3e4c3ca8111094e414e235837d0e853f0e0b284351c4a10147e14e25886a11aa3cac4f320a2151c827849901e20bbc2a08435079e0a6c8298351069e0c140b285d3198e40d43c682430f2a387e202846a8f2b139c29584a7021a03343ca88f51c4a0a8471a47958f2a387a829c29b086a0f3c12f825d08d60df42e980b70a3e1d0a828c0d10a8d413e1778118a093194434b410580860412823c43906be0eba822c35916a5410e1778919860a24624f3ca3d03e9262628c8f4509c125e64c489e7059625e24c4c2c9058e2622128c25100b5115e212845686cb180c27184e706ca2d4a820c6070bf612c23b4c50f025a3da43b4503f9d42127281ec323069d0b4e18182d29d230c0c0d682d2958b0b641a742d385a61ea23c9c79309a928962158427085e3a424e1ca25158a0b144e1503b895e12b40c750398b02297a731c02f019605040968e6300b540de2549004a06b0304355c1650d5540ce298816c977300bc5dc5031891e0dd2664c4ed199140b676d810c9fc73f8c02d502b84da14427eac18f0419324601a8c9096d702547ea4a6189ea2daa0dac5ad036927762d489dc8edf05943b7441b89d62982133c23b04cd106620d8649083140a61da81d4a04f1b7c3438059000a06f2811c07120b940862798546a03f010c035501d861206941494e3781c209ca710c0510725096e119823104b608326f3c08b1bcd37e66a88e371c421b9c6fc48f380f223ca7e7c07700fa107a738cf91096139ae7e789f9058e265a6e0ce6b1b82084c73840dd8bf217ec06e501b94662b4c16289cea03302e404d501596ca2c4425a8b4a9f9f0b24165898495c32b844bd4e639ed21a0a720cfcf0cb23f4a5adc61516b523a618388e89c7f11dc24a4e0582ca0caa6dac0510209185e6688616843307e410c4a618a2e29826d9c62d1c0936a66d48e631b6a08547204249849202da6d4cda90422085c6d94da99b52084c71f492f862e0c54497501383f20bea3abc0390ead06060c0820aa01f056c0af80791ff6034c7fb805100220d64014500b9d8a15541ac84a4a00f043400486c2a00b03240864fff847e08327fec5a103f93fee01380230c763c4479080b31fdf41640084f99814a3e625adccd116b53e4621f83a8969f3fbc4bb4b2f9f222d3c5974ff58266138a700ce011ac2405c7294ff38c5e3fb430449d3862a274a7adc0c920b5225644a8f5a9fdf2ea40fc8a7a929b253c260894c84f309dc13c80289fdb09ec7f646f7809a1bda4b1c95312c612fc4ad4fed84fa00a27f5c43508d12cc644984c1112d26de27d8ea1005203ac24f48b1966222c44db4a858c620af24d3c9a7150a2a5c25f8ab6934f269c26184c115012cc65888b4b097e2e1a458c4c309822bea457c8af1176142445848c19182140445c4a3796622d4425a8af693d328dc18c89e89fcf2aac2818ab69fc3035406b8608941f18545074fd589fa238230bc61716b93f4e456889f096a22e2445c88b0cd2197c46e488b9116196c4474fcf9f9e22aa570cae10c660b1c4bd49479fa6197c32d89469fa725d4334894a9fa3196c44f4fcf913a12d445b4c7d98fa0a227e5c66114613f1e2a687d89f8b185430c8b628c37185430d8a309593198456445a783ee169a7e1c4e70a552d6e30e8b5a9f83197c4e745a787aa169a7dfc35707552d3623b847516991eee13587ba953711dc23a8a9a9f2b0dcc7ca4fbd8cb626827dbcb0f0cbe2a0a7dac5b30ae93ec64b9819713953eb6588865b16193e967d28b7685bf0b7c60343638c120d8c2bb87e89f53196c5b04fa58cb62dca507c61f0c42283a7cfc4f70a8d3e6e28a873a9c2715340cb826b1c253e66054852a9f2f197c3348b7495532ab432d8aa89f2b0dbc56d4f9188ee11e45954cc388c6117405b486f89f6127a42dc86f10b515662ac8cc29f1f0df42244f8d8bce13527c5c63105ba0af24c3c98708a93e1e3ae8b34942f196c50b4f85986e12527bfcf5f0df52b661b9836f15b117b635385ed0a1d384e2888773188d15be1b7856e982f384c60b8b8492cf13ec4b34f7b8242056234ec69d0ef1259e52885f912cd3dde27d87d49eeb140c2828b4c915f140c28288ae8f77065c3dd4e2b892a38ac2f04f6f9c56159a7b3c5991371149e258843f0a4d3d8e0ac815b1ec301240824f5f8eba1352689c4b3097e2bb4618889a982f16cc5c04b5388760fc259ac47709a92c9e00c802707252bbe1bf84a495c30b2c4f44a7d8982130c44b49b7966a131457349a794fa2a4a4cfcb6908ee2cca4ccc999133e26dc25f89aa9333269c68984c51331269e4cd84c3134d29f62628a7c9433231c44e84bf1155262e03b807d014602bc60b497b9356262c164897a93db27b450c4adf95c22bbc56f8f5e95c32b847b08b5295c32c9c59984bd15c13d8625b84c315d52d4e57c84b516a53d7e59584b915c93d762a885b30b492b2e565834a912b12ec26288949eb7225c25e88b08a4702a42914f5980f2) (ReplayFast.packedGroup 6 0x5543d64d9f8b5a3ac2201c08108051eb661587ac9897312c6e241459b3e38440a28dce83f707ec10c43858b52262c1c28fce8f5f1ebc77848278cb6209a7a0c14302d93bc648c85d28f5f0b5c3d748298f9620a40fc87f29c2f293c3f4841c87d70fac28c84e09c2b08c46fcc0bb013123de32c8a9e851323dc12a417d82ee05f41444df58cc2244a6cec5e5051105ce6ce8df50cb236740b98df58c16363a6eac407017a372e218846a9b4b218432d88648b47168c2b04da38cb62d2a6cecdfb05de191c6cd8dfb05de037c08f4d9b83e20d4268ac3b7077234526cacfc919192b862a38e469413103c478497b95c225ec50482c5152d364e28f85409a9f19146a6c1650a8134a6070891496f7045c0f9811893331844305860f133218344b18197166e34a45bd4d4b85ba046a6a4c60d0c1e1bba6a2cb931a83196c5cb48c985ae0ae229fc51d0a7d230626088c4915f22bc46088c8860309b40fc83008ff3183c18687f88e6700643994d3f8092027a685c4f91e8133160648f56845f1924326822e98f313ec81f4c7780824062610cfef06b2004260dc47b13a12b4662684f3158f014424e4a419de211d4255481f863209c417d46e388863f5a264c81f0992051470a4217842e3fa437a86e28f5313ec22442d585aa1ea242bc4611c8d207e0a384c890232b1c520831913e11f3621983ac8f8313e425146cd953a2b445b146c58d8a05140a08da48d8b36740a38e168ad7372c0a18dd48993368c0a08d9a87bf20943e681970fa500de01b82170d8a322a1a3c02107290b3e0168082844319640b9c66111b902263308856800f3534279856b0a8e150403f8cbf0a3e145c003881111cd001e30782cf000e35341ab84f30ad6151c2a084351dba126475d805104420cc429681730d923f24016808507ee0e542a986091fc2022407f87ad04f1022630782cf000e35341ab84f30ad6151c2a084351dba126475d805104420cc429681730d923f24016808507ee0e542a98fe1010632fc044807f023a29441a383df099200a461087be899340ec0c18da887bf32fc253833102e61b2c366848d09920d8e32c866112510b3e27985471a9a32fc25383310a5a08840b986cb0d9a3e4c044848d059e01e460787c11836196426442cf89e615ac2a085471a9a32fc28b851f094e0d5c21a8edd066214b411081730d923f243658f9309320224307881107be031c06a810d059e0d8a1efc07f11ce32fc1ab84351dba01440148c7706ae01440148cbf1d7610d476e82cf198a40ec0c1881f1a8204741a383de98ef129c0868003019a020c143903b0306352410a8d449837350c8268d5087bf00dc1a983df0105239e183815a9043063c103479b8876137c410456b89e615ac2a34583887620822b5c089022e01fc47482210ad60f0441f456b989a306a26ec4f30a81088681084dd076208842c143438cb219845b142498426093a110c60f09e6408426e83b1011204fc0a182870492150421a8343066214b42b5813f198e050c4738d4b02e2088463b86ce8ad713cc09f860f204213740448143050e0144327840d07620d5c2b5434386861e6a124c4dd204213cc124834b069e0c142a084351836147c061825d03b202dc15b85d298370ec465f48e7805a306a124c4f30a8213741d890210492160e6268cbe849304fc6638089027e050c26e90210c1e13cc1d88287086a0d1c1a683030492160c47390391bf1239e1a68305204213741d883310a5a3f0c1c0852d091a1b343a184a70992196433088e68b0701441d88395004a31e2124c49900a2183c279902109ba0ec4044813f02860a1c21a8347069a0c14181837d08c631e41d88023003a035421a8edd1d761d0c304851f0b0616141058248868f0d1c3cd42879a160a1a3cdc64f081a365226ec4dd1a7e03dc810879b081a192c2798541086a35346a78d951b260d426cac0c308d5364e173889c9a9f196444f4d4d879a408269fd02109ba014409f8089066214b42468d3f01a603fc6a3c2ef023934fe0a18d9502e21b2c36684c710cf129c427c3c1197d1e6e81083cd066214b46c98df509e602240a184dd0a8204fc3078cc7050e3b7c3279021086a0cc4296848d1aa2353418881710d961b3c366867d098e129c3cd884f069e352c1098d4908e2351c69f8e9f05de0a94433484f8186414a3cdc287109e353c3cd811c9a9f0cc46a5866104a535366a88d4f068218d46a64df589e602240a184dd0a8204fc66383310a5a12346fa84cd0d9a3f0e36581708443084c10b8d49044235126fac3311b2937ce016805a9b2b364c6a844dd89ba335269cc0a5016611aa26ec089028e050c09f833109e614b42a084dd1a72364e0168d91a096016a6c7c8df159b196c46d46e9802e1ba2473c97501022c8a3cac27105f9022627980890182151a11bcd7d1aee08dc6bd46e9804a0e5213fc027004a09fa2e0c8490cc2211a13fc27f06b904ae2e0810a811313cc828854105de022403c8acd060e331c827408989e641443ca854705de150421a83310a5a3f0c780851f1bea05c4367867d011207ac0f88d91069e36545df824f0422364a044c4f320a20cc429686e902e21b247e48f690a8e15047e18a1301ee037c7808c31079e0d9c0a18e2507ee0e2c0449055010a000c09588e70cc2196c49548e791ce24841368ec118c9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111c1d38d89021e3b6c1dc868700bd19560128447075215c41d38487094e35c40638be917ce109c560807118be35cc6bc80d90b09111e1d889611db61a1c223805f1a69111e4b086b50ca60ec41e483c51aea361c6c18d890a72111c32a8a18821f35c406384a7021d25866b880c70215250e15281ba8fef0f2c1d4458b8fee24cc2b8803312c116162c2858b0c111fc60188ff48e3f00c44a146d3803a03043694709818e000c5dd8b3104691b5e2148fae8d4f01cc7b946558ce20ec429c86551b16109c36b84550bb60fdc6c68eeb0af6133c82384a70a1d19566c185390796195469a8d8d0066176c7e14655876214e4222844104960f2c2bd8a5f1a6a03146c190290d0e1a2c2e18653088e01f43c689d702e1111e2228d850e3e109422a43e98476400a0f6c1ed03b235e20f6c1f11a6a35c402e904a825704ac00d81ed03e6046465b41ed9aea0d7c6c2807506ae360c6c3871f084a362429c83b30cfe1152095cf910256079e2c08d78825735d40958d8703da3e442b8843f074e129c6b8819b1b0227bc8118d7b03ce35ca0f6c12b1b0e10fc1d38d71094e3e442b88113085236340cd8d81048e34743b5419b854a1daa095c43f074e066c6b84113947e35e40898d8703da0fa469a8d750caa362c0b281631ae236046b98bbb054a01c47c48447025519566b881131b0e109c0f683b1147e35e4059865502c2360415286a70ae20eb452784a71b0a01d438446559ae6044c6c384271c510fa60f681131b0e0ee46c441ed8226361c1f484271b1607b48038d3483db362451f8d790226361c1f484271b1605946c08d71054a35d40b18bbb0a7204ae0f6812a87d3044c6c38d7507d236040b081651ae22eec6c585351b1212a408686b50ca6195436b866109950fa61f486a71ae10cd600d806a83db0cdc19a81ed1af91a9e51f8d790fe228fc6bc80711ae605840b18d711b02362c69081c087d315c43538d350796044c6c38a3f1af202cc1d483ad149e0d5c1b084a71b0a106403a8bcf1ae2319c6c0816102ca35cc1f48d8b09a62b52353c57101661a9c4b0ca5f1b051a9e0198cf083db07b46bf4113a07e34d41e98a3f1af2044c6c5904f0d4e01c40048d7302c235c46c09051054a2582089cd7102c635cc0b28d81147e35e4152811312c3258451f8d79207e34d40f584531aed1a9e3538edb1ae240fc69a81eb1aee28fc6bc9051177605846c086f31fad414681f8d35147e35e408582a11fad40fe81f8d8102c205946b88d731776362c03883c7209e414476d810d094e32fc6c180331f01414681f8d8102ca362c0b083c7209e35cc03886a6a09f10bc2158d8d209e361281fd03f1ae1413e1af8cb8a09707bc6bf503f947e40ee3738d788f8b1f1402f4cf1947e35e47c080711ae605846785007947e35e40b28cf09d8f1b9c6c04cf193b2360251fccf1203228fc66fc33d1ae928fe66f86f51f3a28fa66fcec703a635dc2c08e9d19be35ea51fd007147d3dc61088f70a00f074c7bc8d769d8f074c6bb8cf103be34d4018829b00b21a0467c8ec71b02401c80cc1dd1afd3b1e0b08ec71ae1401e1998cad041e08442388d7a9feb074c6bb4fd783e635fa79cc1dd1af13b1e6088d729c53408c690c4a91b1133c60ec8d7c8de70a7c0bb81bb0dbe3fa476d8faf0012042a0ebc1d7069d076e0ed8d7e833b1bcc0ce476b8ed604422e5cd8d0bb610a42b884a71ae207046bc823d1af60e6431c85c70b96168432b8d851b1633c477441c1854a317c7d78ac11fd200340e04c5f8012002c62f4cf18df2129c6b884df204635ca37ccd8d014e10a4217842d1b0e362c6c283a11dd2145c76345b184221be465642238852361a0f3c43f02ca2efc0f38d8509be38a20f3c43f02ca2efc6c48223027e34820cdc4a7018210cc0cd81eb03e635dc6788d7e83371b6c36f8fb90b623b6c088810d05420a9400180cd177635fc6c0807903ce05845df8d77016e35ec11c819b1af93b96086800d0379310639e87391f26401a598c13f02692a5e0398fae94fb1fbc75a4a6f884a10a46c28d8d0af6411a3a1c3c70e8505fe1af8eb480572fa45f38f7900b235dc015817f006600a41ae8d8294d70cf40b84a3f83be34d250cc1f11af927be0398c40864b35ec1928d7293b701cc03a8d7b1b0a10c45df41bf9dca06fa336c66d1e7205d40bd820f040635ea3c2c00100161e124ecc6e71ae1275e19b8d80833705e4108819b14da275c09c494b878632e24a0c30d0116057a3d9ca19166229f426288a2899313243d94811902229bc1898a269277288455f831314d524e649c89ef063228fa49cc317062a2762498c811062e0c544ed492f925e24c449d8319129524be4978939062625020c4c4ad095e0622426ca97120203844ca484b909622b241dc851107603844264df189e23fd238fc71f1be20ff46c3471f87fe0fe46c244578e3e115a7e1c4291d613d5e02481068e770fe422b85a10e7614541f24ef180a2041a22bc3f908ad3ac61dc8e118e3e116a6a4c04d1a91212e425886493a70c5c4e94a59941629541898a988b0729645088313153d136620484d90b05375e23d8f349b9f03ec18584fb1eb130ae23a84b7092520a60708dd6871716a41c5415580ee01e40aa87bd105230aa1c5c4f907163f3a6e2c3870fa91ebe05680ab065e1eba3d6c07700f2) (ReplayFast.packedGroup 6 0x36146b9818717ea080c78884db1281001602e8d7d021e0cc400286870d12170c33e8d7501c60952002c10b1a6a01640008004821f002408780059ae20494054810b1a6a1b0c7d78f81190a1a047f48005094e017c0de83b10b75043e6b8810b1a6a01cc0388d7b1ae6326480b405d801235c40858d3500ba405c6bf829b068a043c03980710649043e09280c31b0e042c69a86c3026100266b8810b1a6a360481d810b1a6a1fc40858d3500123e02005c10b1a6a00cc0c240099b0235c400080090016043c6bb81850d0233e47b689431af2073c46c8d7e830b042c02c8d34821f36040858d35021e27646bc410f9b02042c69a80091ae2043c38f41318d021cbc6c441258382361c0c281251af2042c69a8113026235ec1008d8300660ed481489330d0201d40058f6d1b0a06ec21c8bbf046e3602100c1311af601ec0e08d87030a0aac0928d79021634d4089835704023ebc03a8d8508722efc05b8d8104820a7c2b885cb0f0a0ec41f0429f80ea361421c8a5e840304c46bd807b0382361c1558113053e08041d48bbf016e0e9c6c082410b95080614f81c11b0e061415581251af2110421c8d8d1b0a176c03a8201075615c4152866d1b01080615584391b0a10fc6c58bfd0de207046c384411b1a176c12a8331026235ec08984a7040226446c04201830a10e46c280750d4619c421f8d8b0382361c2208d8d0cae2fdc6c441318382361c0c282ab024a35e40858d35022601cc0bd89ef07323ebc2b886eb0c723e748148d8306ae0a7c527882d075236146c680b50b42176c09882010b920cc418a86e11b010a7e0858d35076210da0e0c1c11b0a01d42198185024a35e4089829f13de0a94223429f824a35e40e08d8500ea042c69a81850866162c2b8829f1b110a960c281251af208dc7ec41c185ee15c41e382a51b020f840c281251af2129c0e08d70854b10cc0858d35024a35e40898bbf1af60f1c527857102563eac6c18f6d00661a0402d83b71b1106161528d87030a0acc6c6842d1b0a0bde1e38a4e854b0a946c581251af2042c69a89d91b0210a42128d8d1b0a01f43c642b3822606146c6842d1b0a3e8437c82b1878e0f820c2c2a51b1604946bc810b1a6a27646c081850f190a960928d79021634d44ec8d810226109c217842b1b0e36346c282471f410916340805e846f0a946b84125846e04946c34237878e08da11ec033126508de158823d1af6090c6c082451b1a0aac2c08a4f1b0a092c2d081dd03a635fc1998236856304946c38113086602dc0108581078e1fa2092c2ab021634d42c081d3019e35dc6c58031084e29746c685db02490ab601983b508ad0aae0f68d7c8313164c5ee412b879a387a092cd89077214bc708410b9aea35c40928d8703e2077c0f581f31afa35e46bb8d7f067a0a8422986df1fd23d2476d85c30dea042c53582550012112c2e24125824a36341e98d71018204ac6c5842f03d635dc08981df03e635e46bf82a108a61bcc7f48d8113b63eba067c1d91b120ee421f8be917ce35f406783af094e06246b8805f0d023e7467c82ab03960a6c08842ab847a09146bd8d8d00e61b5a067c3571b0600cc1af8d851b120ee421f805b08ae176c6c68245019d00ae6bd829b1afa019c08982ad1b020cdc15982f705620aac6b8802b0e12300a17bcd7d055a360419b805700ce044c6bf834f022a21dc17b8d73026a04fc0b586cf0cfa10f2159cd811af601e46b982f70f622b143f542ad855a0aca15acd7d038607146bf833d040e083c6568ff4856735fc19e829b00ae019c15a82b31ae204547d3867d087a1eb401586810d0e33e42e18c1102d6327c6b9443d9ee23fd221bcf9d00bd033e3458653084a297c5e780cf0ba2363214fc3b71d76360a092c29f1e7204946be829f1aea044c0f981e91a6a35dc0bb8d890f563de414d86810d0e3db42e181bd0a7610dc2b88d810eee16c46c58d7b17fa10f46c2453b848e360421bc3370a7605c214fc125175e35fc6be8437022636243f280b700f635ec14f8d7f1b121f9421b86d319be1f123f2c247048209146c08d7b1af20a741998f3d0f8b3fa47b686f50d02093c1088d7703d634d402f83b71b061dae1ab894a8da73c8c7d543e9866e05c2111c0c307d10616033801f002a00842bd83c70309079e69a81e70846088c14fc7e51af1088e0f38113202e1b9c14d832f1b01079e12282471d8e35e20edd0171a69071e0e98d350d863c746bb410f853e4062033c1c703ce019c0e385711ae2043c1528d8103b6043c14d8113065d076e11f89ef1af5019e3698d35021e35c40338d81054a0a7c0ed8d7880cf1b4c69a8423038e009400e811300ce02dc12386f91b1a3ad4111406780ce03040958d87084e362a369c6d30846071c2b88d71018e009402f83b1074e129c4b0810c8da735c4063868119f2043425386d314de361a369c0250846031c6b8868119f2043425383c7074d111e6c08bbf1af5071e01281c7075e111c69a83a90762129c6b880c70cab1f140864447804a1fdc0e3cd71018e108c21c8d8500ea416c6b8843f1a42362a087cd71018e043c211843f0872362c6c280751a422b02087cd71004a044c22383a70752129c2b886551b0e043c69a86d3038e1dac6bc410f804a111c1d48571074e043c4b0cedb204e079a32ac4470caa362c0958d35004a)) (q (ReplayFast.packedGroup 6 0x20f65098b328f2b19a448d470788f612743608c1a8e0301a408e46e1860a0bf455c46df99163e8c7d946c186ae3e4235bc47b142603a41ab849c8cdb274c52540db8276036c012863113ae3d4c059816113ea0ea21a3c015068d0bf61868309060a19b417e86b70cca037c6268d110cbe2d2c070892a8d6f1adc336883d062609c417e8a03061a0c243608fc1058a0a2c37d8fdf0dbe1e52360c6650cd91ade33686b705fa197c3328a3285fb1adc3368a03061a0c2432687010dc2278c36082fd0a811b0606f8c4d0e0d0bf627f898504da23bc50a8127180e0b0c13986c10df63f7c19d82fc8dc31c0460382c30cda280c1868309107a0bd44328313120609cc37d8fdf0f2a19a4370490381be3134425488f8a3e2742443c07704510ca621983288d6f1adc33687010cd2237241ec66d0e0219a453c47018cbe19b63368641060a0c245ee8a5f06ce313406f847b0c52301c16183c306ae12c47c8858d0aee09a4380828b1206265a380c2a30e0219e42f08abf0cb62aea336c66d14311bc60938e371df61bc2336ca03061a0c2418284ff0cda2aa4443883d111e264c32d8a44932711dc09384d50ec21bfc4c986591119264e60382c31c6e240e32d89928cdb19b435bc2e1060a2f72336ca0309fe0c3418483050cda30cc35b4793824e11dc7bf82728ecb049c23b87928d6f0c3418287651c06349435b8e748ecb0c147be46b788ee049c26a87650d6e40344fb466d93f2240c5248997155a2a643368477024e13543b086ff18a20b0c60386ce8f271e4c3ca4707930a23bc0708a0a8adb014c2b687068dbf197c36f49f78cb227da4c8ceef1de10cae056832a8aef15dc4c84a5f88f6298a52ecf9715591b060a486c10d7e1bfc3ae8f8d051528fe23d8ebd14c528663268540941322ac42480e110c5280e1828a0317b9213642682731329280e50186290906145c2584a03860a2ad236cc4830db127d632386410b0a0b0236cc6d909c127be1618c0693470764793822892f325e44d18a8d058a280a36cc4830db124ee61b828c927324e449d49db862a04e24ecc6630cc22d421a6c34d09cd275e06c813a9393283c3128a3281d303a407a8028938f0bbc783430b80660c2a095c431025526463078dd6931313ac4c44969860e379a0f6c4f503d9099e061826692c313e47c743eb89d60faa4a5c2d9207918563198614928711ec5684941817a282249fc4f309451b9606486e491b309f415e425b860a096a30bc641201d185630a861690ef09ec79f485d95d22bd42828af2908b0f8465f841c905b0f0439a481f809e3c0a3fbc42b07f214d465e8f9b10bd1fc627a8546859f084c16747eb83e239b23f4c04d06b2102c1ca47e58862387a3e2c5f919d91ec607c80eb0ab11a7634e8e9a8f5b0c1c24247158e2a271a3d5c6f91b8d1e1627b83071586304a3a8c37b09391cbe06f8f7a8e4b072474f471f8c4e294238ac65b13911c260b08f528df330b43a546f38b560c1412f8ed08de303840a446eb8ac6314c2e546e196ea049c49446df96ee049c49546d78dae264c4e582c913011b5e36b89f5059628ba36bc2c5058e2b3a369c6d3173e16fc5d246d38b6a16e45cd46cf9cd6406a35ecba3175616cc5d4466d9532038448145eb89f212722e8c5531e69172e136828c8b93090c0e545bb86060b9c2d8c2930bf60fd22d2c47b142612742c5c05106ae0e522c4c03906ea4124042457d832e1dd437e853b9b3a158a170c2e1180d111e16c8350887b10f4223830702ca091c19782d7090914a656c8ae306da2c4a242c26506a1115e31989b8888f091c702444198c22f7221ec165048e1e3403c832b11ce303c2789000886f07042ae8ef7003203fa1d7c54b0c4615f21ccc26d18f90d3609a813b02c61382004c42d00110d263f783a6867b211445380e110b90cce17287dc864b0c4c18c8a8686370f1c39a430b876e0bee7f1903285ef1cdc3a887288577032c5dc415982b601240ac42b583f23d72159c0d70909075e0eb8e9e85570b740e28321056d0a9628e84330a890a7e2d2871505f509060698136846f01247644203809202620e3c62d03920af415b86070c0217cc30284b1082210fc0b283a3016e3fcc11c8061038e07d2100c51b1be107b62f585f518d1079e01c81430d7a04b20edc30904f20a5a0e7c38d195107363268d92838f013c022811a8383009400d80fe8377192c1a441878a022d8a0c2cb671eea2dd2098c5f90c0e0aea092c60d18c5044e1838134821f16b4235410b88f6342a071d0110655033e1858968818b0334392407383f2207a033c121127d01760b285288057102c7a6400b860e0d32004c35517850016002810b03da049406280091b0a35d46b8802b1af2002c3408cf91eda0f1c1f08a4f094e15c477240099ae2042c2168008801735d40158d791ae2042c69a81ed024a031402c800b078e000c6c18ebb197e15c4253902d204d00ae7fa810b1a6a07b46be802b024a029c0898f790d1219f402e8d7b19ca16c46c0405d8056160474e402b800a0a6c0158d791ae2042c0ed402b853635c40858d35005635dc02e8d871ef21a0467c8111094e0c6a02ec10b1a6a109c2148d8b1b1a1624067402b839a073c6ba810b1a6a0ad4015400983ce3632002c009000a35e402e810b038d01760928067022601cc03a80711af6) (ReplayFast.packedGroup 6 0x16b4047826097fb012402189a303e92fde12f82e306120d4212cc2330462096410648a186de0db445045378a6e407407e860713ea09e24f8c9f114c52fd626188ac952b196454a4a4d86de0db45264be980de31ea5f3c22117b20c0c78d8bcf83e2351a5e1ccc30a852db626188a8965b1964547ca8f15e212dc5734a8f897a130c596486190c22a3a4f8c38906f603b47508cd493bf13dc47480d311cd263e1128b6c85d30ba408e497d81c230aa498c30504be3c6a408c5b517191d4613589de88430e0c210449f9d42127c07f802906f621f224fc49f0ea203a2165c93110210b2616582c70592263a165c9f1059625f25ddc75d02c2042414a4b9b8bc6159247bc66511ed2e1e138829e96d3145c26e4b6781c230e2599c0a716652cd62768a2c8e4716b43914b33865e002a598c38104ee03b258dc51f09b92c4e0748a1296131a141974aff809a23a257ac26d12752aee32f8aba95e73a8c4dd4aeb861a0492522c66514892ba67f0810095cb121c55b412182420c0256cc6331ce52b5627b8ef495a707e40938e2c95a334c47488bdc959f097c4d34ac78b563b7a460c8c111512b0e0d781a100512b0623d888e95730b64488c323056d2436488890c956f18c47384ab18aaa1d224dbc37b136d2abe275864e955b005c04d415982b2026c47344ed88fa13b41a6c34d01a6139a555c60f0c1218fc24f4aa5953200a2551c043089103b607e80ec954313e4550849f093a0df40744aa189f211fc75080e9071a128a54ccac7093d250e4a1839514bd2a5645c84b71159071e16e81c69527117c2a34a9181c63fba525ca4b04e503b6076802884cb0b5c132834e951b13ac2a385410a36117a1f6c6611dc50fae28c84e107d61f6c1f68eb8950326f41658abe94ff0c8c05b493b88ea038449d849294e7034c0804a6f85de19b20a4cc4d14be037c0a4414b88ee3e1413941498292001c0a54a6b81c231fa281c85d0a0614245754a35861a025427e815a93cf197457b49e584be279c71949d385c614da3c2cbe11f5919b6607878514e90c9633689e50cda0c9451a466d8cda0c4c4e989fc94cf0bbc1a74a4b824e3dfa4c6c60714c506c6750849e83470c24224898d090211fc0d881a30051291e5238a4b07f60fe46db4a4b9cee0ffc6dc4a479b7639fc1fe8e7894333c444734a03861a280a42cc0bf00d520fe42c883e91ff23fc75f41e184ca07823bfc7830efd2166070885891230dcc448429f83f20a7a50acd390fb523fe33088fe875f1acc1d747e18aa21f82501c5ad012a08c24fcc1270102052a4fbcae51f2a2bfa4fac37d0bd527be2a88fb493db0b944f1c3030695276e2d484f513e5269e1838350931b263414b47ab86de152c3d5499f8c0e33524c9c0cd099e04b24c6c6070891253e23a86230a960dbc2d149038a9615843398c869203037c25148ff8cc62bda47ec2ef090923ee181835091f303dc539860719aa17ec52889b891c319647984145828a312a45dc8e31ff213d40974145828a051c0a08d969147191c1a846578cae3a2244ec0810009223632c8b0c90fb3a84224486581d21282430c4791521122e32c86611645122624584890051116e21485db08b521361828350908f336477884a4882b105447841fd897a22d20bdc17b03f920f603d8d008fb301c436147958062309a3b3c4a920991d760b088bc8a03140c2808af08e47183c39147499f223b32389c4c30982253a37cc65b11d91bc642380e110c11b86495865b124d1af65b086af8cb62d92350c59d17b91396275851909c919ae527862d096114de18481a50531144e061846e892f225444e44178da61af219dc41d1966105a17ec0950b5a3aaa170c54b0fb109fe03281f482d3342c30189dc810f0c3417e86e1092e021c79d82fd0dc2280c043849705c2240c182864d04fe299c5b4812702d227b45ff8b33133e038419d87130e2e1d2434d86a1092a251447e836707fa01fc1ea88e116350cee09389db170d05a632681690676037c41e433b96d2049c13986fb0e063f7c34d813906763c120b4cb69024e038471b86fb0e063f7c34d816884ff19ac24b4087892e19ac50182fd061a0c24481849705c2083c0438c331175021e32086470c9a09fc0438c3310f9021e3ca80871866228a043c127094e11dc07089ef1c6e1bec381875d1fbe1a6c34f88fd09aa276c4a2849508560ff401c80870a261d9c346449785c2240c37082fd14060c3418483050c9a191c3208497154223ec55b8ab104fe2a4c23b80e10a6e166455745378a961674540836f0df2125224bca03060a0c3417089030dc20c2432686470c8214dc55588f9154a09fc54886af1546125c2ce8a7e892f152c07084bf06de1be424b46af8a6e280c18286e10b322aaa29bc30510ca199c32086470c9a0c14184830d120614dc13f8a948a6f0b8418683050cce1bc447f866701c23bf43a2874f0eba1abc52281271e0a14dc59a46f18cce0b841868305109a301c16188ff148a049c3788e370a623e1c37d484d891a1b8417e8a03061a0c241828a471202269c446812713262cd43b086ff109a0b0c38042e185fa0c24182898d06120bf4584427f93ee0b8431487d513c609fc4fa49f794261f544f181c113eb0f0c7c849e38c52265e23d84b093273f9c5694903860a164c432c2fd1c8d05a64ed8169170d))) (q (q (ReplayFast.packedGroup 6 0x15120b0c2e311f6079428f830301da0b8c3088ee705aa181c30085fb0c0a09dc3d789f102c22ba4031822d06060b5407682e30b2a1402116c0ed0c223b9c28f860704ee0b8c18182d50f5e27c430081610b3a09741cf834b06222a341108849045a22fc43988ab0eca220a1cfc30305c61214076839f016e0f1c4a64161890a269c12f8c13134e13dc56a8b1902c205940ad87cf0826150a091c4170245187e2e681e50cdd174e2d988108b9f0dcc5a345c98cba235a28fc0ed0a1316744dc42299faa08a20f3c02515c903b618182e306a2079417188fb0b92097428480ed05c61f740f3851f2081172617189e28b7716846df450985c626e460380ec8a031f740fa82770b920d3a166c50105991056005833f082a3fc2281c5470a82125e0618e2486fb23341b788a8865f0fe456b42e5893a192425242ad823228f20f3c2d3065d03b64e980ec835b382c5e38d4281db03b4171866d137103f65868adb08a22be2079ce8f1d260ab474a40ed85c603cc47c830301da121417240ed81e60c0c5fb81e709e606b416987dd0532174c300827701fa27cc076849706fa2cc42d7449781e6079c0d6898c85130a24517422d916e22fc28488de83cf0c0c07981ad0fba09dc14c80fd17ee0b4c2e980ed0c02079c598849b06fa16bc4f941e7835a16ec07988f9053e1f7430385eb08ce12743248605094a1e141f0827706060a6407e8bf7013e296c4eb820b06620a042cf8581059a14845f8822d1aa2350c6b48d371aca35bc2818d5309a603340f341ad892e274c0d6449781e623e42c98be71b1d0a7e14f8496836706cc38940ed84f203b214fc895053d15be2798ede8a27097c1a845039aca34dc1ff8d6a835b06b42cf45018a0235641db8e5c8a030ee41d98d5685d301441cb422d845a0a845e38e0a859b356c72f83b51cc108b611682cd0bb21a1c7a18daf076a36c210ace3d1b56085472240f386620a044bf8be701e509a66d48f0e843740d42a042198866144a079c2e9066203cc16185010fba09a4281821b0b22236c45b88ab11aa188c23a82188437140c174821a8a070cc407982c311f60cc407981f105860472280c2e9035a140410dce410f0a086c46d450183ca12e61818f1a882b091c58443338a0621742808afa8367333c0d943198cb62b72174c33101e60c0c16187b885cf196c59242e597ca01ac07e8298853f231c25c88b6852f05dc10b81bc8373199c50d41878b6a16cc5ae4185830e06120dacb510cba2d8a076c0ed052903ce18180f3036a39042dd82e707ea17ec3138295009e040401283aa836b06d43c282e303710a2632d8a32837306e40da89c90b22086a138c62f1d49086e10d88aa8373236c0dac1b91fa206d2131c65b13f906e60dc81b48437086c23a880704b7196c468421b8cb622e210cc5510b661e420dcc5930b320b9c387878b0372086445c821b10d60c6443d41b98e1e22b44348879063209c40dc421b9166214c435887b0aa216cc5c3421988ea201c14b8855119621fc3bf82b483730b9c2c9878b114e21442a885b3053d06d644d88b5115211d42cc8807119906ce70d8b0e81e70a24174878513da0c0c17283510472096c17481b5037208646d184b516ca24542da89711a0a03cc4ed8df9162e36fc0d9808112bd0866172830306a227b417481b5037208e412d824b19fa3a144ed85b51b4624ac5b2897101be06cc10d41b99ce6086425a86ae836b27b418182e506a20ba44938b61168e2eac4b88475096a187c06f8cfd09261d2c3a2867903723f7c19981b51725096e37190090a89086e23a84930e9606e432d8b2512ee2d3c040821a843339cc10c88071a81086623a86ae836b0c0c17283511756092c0d98973036a0b4c0c9821914ed06d64b98a2f00e629da0d9c2e50606173c2d581b3036a098c0928415164e096a199c36f0ade2f4c134819306650ba618182e505d10a2614489b8889b1134590456f8a9a15ba144c2e5060616ec38f85cd183a0a2460b8e851ac628dc5b683b71f7e39f2144c71f0b9a199c18182e50b7629442fd8295183a03cc38f8289161e2b8c70d8d131d090a261728303170a23f40d281e5012e0a225c2c4bf09722ca2144cd611cda36f41448f42830b2d445c285090309061e7ba818703092db632d8afa960702d47ed497f92fe1c524e4c41713910ba62dd8c1d05d125c614c8bbb12e21322577c36f1ede371a4bfc97f13a61e824c6c98d0fb9274e17383030f733cbc2dd478b8606097c4e981a517fa1e2a389cb0316151c3e17382d304ea18ac38745598c762ffa184cf990a890a5e466871311950a4e5d985591fe508c604b84630a8d06d618481b50f7206cc2e7829301e62db20edc07b00ee08c20dac1b30b5a0a5c0da860515dd06d60d987b9052e076c30281b4980711ec2f54bff8b56183462e4a9b965212f45714861953621825b6c37f04f12dae2798dc495632db444d49ef81f203ac4b746f18de222a24e4c5cd1d09270e52f8e4692c719bc008436187560d8424e49618aa62ac24acc619139123864708ed4929b147c2a246178c7e185a486c47f12c1242e320863d04b11cee212873a8dcb00bc37241d785ae075a164c2c91385130626089628e27188c4f745a79406169c5b544c586d2153c2b044c1929a1c4c26289588977243426084bb12152ace3318ab284c3) (ReplayFast.packedGroup 6 0x198457946a181120fb411083dd126219e6330865916922c8c494897506e629aa33ac93104411816060846a8bef0b7438045e7894e2562268c47f13e9065631d8ee90022059411c8e05068a18042fa84d08167038c0598327039217540ec81948bbf013c5fe45cf81de1c82153c2a7104116d627585468b630d5439d45af83a6268a200c64904b10fae26184008403303c27b83eb040109a649189bd1672100446884c304d22c022bac3730acd15ae2618e728aaf1984378451f8092147a291c47b10c914062798706862f11e481541b3834a130c0d9408981122f62172c60313de1ea2044c59b011109a616c870083fb11ec60d8f9112c20e0417240898112115a0cec3230695022604482af03f902260448501033a07f416c87de83fb09a42ba8089033a03bc29181fd112a0b5c2c88c0d061107f607780890a4615d40ce81fd0b220c5a291c575011206744a5856b0a46155c2c1ceb3166915ae16c85910ad515d631989b9033a02242808447888e19342a38541086a271c235456f955a082a0acc4f7060e056224bc6590c6615ba157c4dd092e4082044c22101120abc3ef456f8cc234c4739840112510556330815481131644044826984d20672044c221033a0abc0448633137215ae4a584f309ba408438384350ac20c4c8228a5a8ac313748108b352049155e23d86310a4d0c2623d830914250d968058010862f313423d830983822ada044c08908ad0abe16b819c85530b5c0fa4089833a0224134c2d7134d082e27b89df143102260ce80890c96255a044c2a9033a129430285f70aae0224182822b1e4e3ffc464408985520224105826919d20c2404e4269894a155c134420b855225842524089833a0b5c15484a50c0a17dc2ab820b0aaa180c2758365062e027c15e81df022a36a404442a9833a03bc3068eef0ac20c1c27b89a70016111c7b182a9055e36d47908aff0fd915860ce85610f922c9c134c20b04d1045616b81148ac7097c2b0c2d71099140e161866c833b18cc4dc819d17b229d47cf843509ee166c2818d39166611aa2acc25f0cdd12ce1868558880303842ef8e230c6d0e3e05f8232862715041a781650a5506765ec833101de157c319838f041e16ac71986f30b22097c4718e9d03ea0bbc2cd840102060c4c3d986610de234f46ef8de51bb600c40bb819d04a90c4e2008bd9071e16ac71988e304be16443798e9d0b3607d417782c3060a03bc30683130cc21bc4558861b0c6e1e7c37e8465096631441458b43140d12ce4d48efd136510065ec838f08ae097c2c885ab060a18342b78313201617344b1438f8b360e3a1eec0ef1a650e3e1ee838f0c662b64261878487bb0e3c07786610cb22d24591892914622734587836b04d60b1c5b3438f8c6626e4330838f0b362f64200848b09e612cc31986590f0a3c3c3d0863512522dd425e808107ba2d8c46e8a5f05de3d346dc440188fa28b44c48a5b1eaa13b21c7c633137203bc330861b0802166c2c8838e8803196431b8a31058e27321c7c79f08022da431986591a6228c47df838e8803186c31986591e1e1e842458d3116ea24a45188081058e0f7431b879f0daa1584200438f8dfa13cc480838e8ac3111481045238cc619844ec84bd15ed07f633081fd1135147e0c38203014e0832280c65917ea227a248c4c309210d761ae84108323064430442ed803e00842ae419183223a8204fc09f013a005c17644b7814a148a0bdcf3d1f7605ea259cce90a8d0fce1f984b08823060c3fd439f8096263a1a6c66114e10cb648e890f0966245217ec4fd05f90b56026825881df03bc3f382d4864b188c11842b999861fc20e8c1d1057201aa18bc34d07e22d4c059810909c506060c089f6862b173c59043038d8a15ac0024237846e151a176c0a502690ace15984b08573104415c427f84fe02da175c65b153612dc2618aec85c7198452240ef81de0bac16a42cb86e638bc7614201840202da0e5c0b503950a8e4498891113103be28080ee85333edc32d81898cd22a1a077c18905320b5460380ef0c9a1f342a341619c4a1502077c161073e03bc08c4295816a0cb2118c54b0aea19cc2b141a5834a381c59d41a5969237445a2416182c206942d882d483572d1c2da8b4a830f385411541818a3e158459b416182c20c541cf8299030e13d414a81ab02c2062416a8c070b6216741fa8193030207942fd82ed01be08c418185cd064e0b2c6e989470546311c3b987791fbe1a7c17181b31b810b8e1b78dc71c5637242f39012859724bc1658317064a2a9c3b982e3054619d425a8dc9056a1b3218cc5170db1061e0b08187062b16645ee418782c2061c181c303172a19a455f43038cb62aea0c3c39f05320a540b083270c2206242d785cd17ba301c2ce83f506260e442fd82ed01be0c0c6e982a3063238ac7438475030e2d32181c32506060c5c1b784b5054638ac6e48583062a218218cc52906de0dcc18c431794b227a418a831713a906260b08188852b03dc14a41ab83562fea181c303064915861b5836f1639147e1b6836f162903f674c80fc8a03058435044858cd2197c587439f82c2222a189c63b155d0c0e49c82cb05c6152c2b082e106de29344ff831315110b8e3bc869f1e26374a14ac99f05290b560b08bdc85332ad40b0c0ed05c61c04171816106063cbc14c422d887e)) (q (ReplayFast.packedGroup 6 0x15c431781c9057a394c0d0820f04be024473641a185ae0cc401d829b040e39a466d8fe90dea09243f541358e4a167a057c2db053e167c01d82d70536072470040ad8de2212c2dc833c815701ac6578aa2807703bc17081a10156164401d80ab0b2604d4622882481570b0c0d780ab055e17dc28040ab807606bc60782db015601f42b08835003a005408380af015a175c03b80790fa620e440586d310521efa0d7cf6705b619ca0d0c03b034216643db41a1807604d44138822807703bc01d419d882e173478a86e102aa1e845698fa483030c4400841578c1a055a0acc1c11149036e1ce80e8813f18c446c4061957a197c04f403b80c200ec4988440813f2a045cb4061813e166c030409f80c21664161803b17ba16ac0d486f31e4e2792030c13504b6233201dc03b17b2027a01dc551089a0b0c01d866d0bee1cbc0c080db00c100ee34c859b0d321134161809f039a269c3d6819d04ba00ec0448159035e068424482008077078412e83070c1a055c66187db087607640f8803a839b11342a8809f05861a640eb81cd165a02240c981d70c662b4432c86610ee507362268551013e0b0c0eb828305d60732141c44d0aa21a641618591013e075c30a863315a219643308e730ee61e844948ba116c611d44be82830fc11a6609a83ed013d1546110809e8a7f14fc05b426989e62a4a04fc09f05c1036e27986b6813f113416185510d32166c3368c070b2214041578a090206036c37082690e42001404f84170b9a3e9434e8dcc8e433c5404082e785ce2c8206dc66d0b2214041578103180e282430684f50b5209a420b85cd185e193c06d8dcd1f4a1b8434ec12702a91a662a882c3180e1a722a8c44d05861a6439081d70b22318420b877f082e273c5b28ba3169629ec5d48cd108ea09b42a887908eff2d6c32d897316c2272c5cf8ba5168e29dc2a881f908ea09b461485328e431a64630869d826a35120ebc4f303ad1a6634c859911be16645664699826a0b6c12d8b928a333fe428c4673826a238215ac699056918ae32c8a8085cb15a417246238cb6244a0abc4fd02ad172649185c91379178e2dc8b908b93038459c45199a7e047a138c1270271055653d865b14ed04d6138813502aa363a289c3050a2513b67608aa689cb1724461436d8382243207cc72101f20e243d4419d860e0672118c19704610c9645c889f115a1eac46b430386de1412170cbdd04e318ac6d041e38c461f8c3398f16837f0db434e82e0828b09f41384135826a01f403b801d002a007c03c80ef02aa157c0df81e318c2303c49887d30fea1efc1ef81b7028a09b406f810709da1bac14684dd1032178c37d84ff024e3d7a0f1c1bf03c618ac52841e382aa04d4418813502aa1f0a0dfc13502aa31843ff4135889a078c0aa82c3088204d40df82af81de17dc3368060837f0b0c0aa81e3089a110409a893118c21c040aa80ef037e34c43c287b9032e1dfc5778fa8837f2d2c59f8b470b720c9209ac1350303072455c82ab037d04d66308e73026a13d40eb41358c5e072446c8ab90abe1654630893101de0604336813506060abc2728b2f1a621e143d087b31a5238aa272c4eb0a323d1427242af9572078456281f506420aba181c55f03020e440c98cd91e160c0c3c28aef12290c9659f89ab12b60c9459547b992a6257c3d5896c8f6711d425a88068f17152c375477f96222bbc5b2444d889a2ad2192c19706491de67ff82b68c3b25540cb89a08a0b12fc30e850514811cee1f08845083d078e16181e309e6075c22041e383c6113616d89b881fb03f45c1844d161918d60c7818683c7318472341558ef219d40f1873b0c6a00540778c0f003a1dfc08381548eff03bc6078c350cc2157c00a801f036e01e43e587d1102e1ef43f98197024e38623bcc81d03c51cee40181e384420b0c5ec873b08ae075c32684f506a2079c0f1811c83af15042a382ab023a40d40eb41cd94c213d43f88a8f1486117423182ab039a02da3b9ce7312522d8c57a8a788ea3013c0db473b97b20b0c33684568e5f09ec0e18a84874b212c32d86f0865718042f98d9e838f072415b8ea7111e0cac0e341bf938e0e9405b4091837e093a010c01500420e5c7e7406380f6221a02ac091034e018c1c480f900a90af613d81c305791c864db8c788e2708ac79381f48ceb19d45ec434b9e9e0d2a387c25f0dc51c162fa8dfe8dc70c1c78d46d984e61cbc09c456f82c628520acc1590ade3c42357c63301de1b3a350c0ef0cb20b1c5ec80ef0cb21a84330893111b91a8669986a10cb2198451887bb12e91a8631987a08cf31ae4382449186de1242163cd33058e3f2a294c26d0ea10c3e043830e8a3f147c12c444786e61252157c065016d079e5ec811588ae088404481e705861c041f686a103ce0b0c11086af055e0454498808907221964330848b1e1e24a429481970102369a08ac9311a7e238c08a42af8d420b4c69942a391420a8a134ca4f1111079e350822105a6022416b82690d5e079a134c6a104420b5c38086a1044224c41698269055e111a134c6330cf234c20f3c65904d1018616b8119023a079c03081068dab0bbc38046a18d420884366c2ef0d5f408426e8435023a01a430246a181de1a8404486af0d420f741638221126219845038a0111da24d41b986c581c2065c7678c648d5f) (ReplayFast.packedGroup 6 0x41708ca5194e0d2402d8eb10d16176c3298e5708aa1ddc1fb835b0b0d0d26001805d094e075c6aa82e10caa37f202ec1d71aaa0b8402f80831ca20bac6d58e531c7214e405d8e4900021a1c2e1805d07d2392a02ec0a91f3216d402e40c19ca6075c6aa82eb1b5638e40418e510a7202ec72482e103aa1a2c32980c08657109472742eb9c72075c6aa802d1ca6000417080831ca214e402d86830d0e1a2c7e485c30ca63d0470e832b1c9a0bac1fb83fb06910bae17080831ca20294646808508aa377421282ea8657075c6aa8e53005a0b8402d868b0ca61a0c7e480831ca214e400080a507fe1d5c0d78c8d0655030e0618ddc83af394c00082e10106394405280b91b5638e429c81d71c9a0ffc1b1813f028e050c6ee8e1d0186090472784cf084a19e465e4363817236ac0418e5103ae39347298e390eae1a4c2e1873683af00040548ca5194e0d5c1e281d686a704b40668dfc86931e6c72740018106394472a80010a5e394a19ac0a90f4e1ce422a83f707f60ffc7278f511c990b3e0a18e1c800339541678dab017202ec72480c11aaa020c72882e10e7a1ce47ce87a70002016a060c2e10106394422d80c0865b12a472942cf80de020c7288e55084e0b3c25387a705c2020c72886810e7211541ff83fb1c9a393c1f083c51be63552167ce5500de020c728842705c21b0c2f68739099e11541fb83fb059d0b860418e5101520ec472983b90766355472680bf01720d5c3b58e491b5638e41d38e570bb614e4253832d05c23952196c0831ca2394c1dc8d55017e39241d98e4d0ed6395c21483b101520d5c1d384a71c7214e405c8dab00de176c0528dfd08b20a7439583fb06573774175c0c31c9d0b860418e51084e01bc22c85ed07ee0fec26782cf9dd6393a14ec1470f1e40120fdc3b70ed63932061c13f028638740698c9c8107020c060cbaf1cad020e72981fb1c9a03046aa80bd1b5600b403783b700b61a040418e55085e1b0a041c0c3018202f46d58e3903f639346aa802d076e016c14e86831f92392405382e11c3a050c16780831c8a083c49e42e18d0202f46d5806f0d86029405380a3085a393c40a84df19863b8214ec6831f923e747248e3d1922322c1a98ddd07fa04fc0a18e4f1c3a034c6878d0d085e39520fdc84f078202a41ab8edd0182355405e8dab005a01bc0fd8f81085a393c2028eb70a2e119a0fdce391ca6129c05e8dab00de029472a8531085e1cac2f6813f0286133c1f98e1c82bb07ec17f406782ba07dc0334287907e224a126c3b9184d00ae0d185ab0bfe17d42fe86010c7619042c881a90b9a0af40598011184200ac211823304b216bc0f881ef02ea0c74143824d07b60a7444240b38c0217d42ac866f064e02cc44041a38b56183418684fd012a367c2f8832b0e0a17f430b81a9057903ee27d80fb0345052634d814885ab2e7c32d8ba28593101475b87e50e660e44374881b14590af630684a50c7a1822157c5910b990a7e01d897a85331dbc21e42838f1a01dc21e427f8d923da43658f93019a413409684a7099e1482131c1e104fd03b63c2829904c609240768fbc84d330342a342638586098c603821a84c7164c12486670492129c1318fd105860a641248b6d12ce0fd42fc84f314c6408426e8435023a07c406083130fca2cd2131c24904d2092414c826304d6189423a865b01da2c1c44f859912622c0430e8a8a84c700ec13142698cb62b9a124cb0f04922232132c1f904b71d641394249961e279c2cc8afd161e121454180ed0fce26744fd826b0c42226c6188a510e3e086c2fc8b05126225440cb8a8b154e11d43bd8ae30d663cac66a421b95e2196c576421789760cb2103c65d10d908062b8829683b3014c16a407d80ee01f420e41d7875215fc76c84ad0691073601d82c8838b065c0e241158c1a04520e2c0ef130506ee2bd8bec836f2a3c80a41af884a0fe442f419d8b223e4209ac475059504c657e865b160104562d48ea8822722a425a88b482130eb41d580a90669024616b8113021206dc0488109035e04540f882d70b3a00ec4d3819d05ae0cc401d829b141237746f18131041e093c37a8fe908a607ac6ec413185ae00ec6f18ddd1ff2001401d829b03d6376410b8452822b0b5c089866d0122044c08481af1d3e0c8c09a81e108460c8422f82d70a5a16741d8803b0262155c69d8de903ca376408a83f70f2904c601d8595026104d608482d70076269c1d2813502120b5c048859d022606bc74f89a7074a00ec190832308be37a46f185dd11b506be084811301220b5c0d781b78cda040a0d7c1c905ae167401d866d026206762ab8135952a37aa098ca0911aa22ac44188cf10c622dc23a826d075e09ca084c2d70226024408482b7064204c2084c113012207140848131864609a2084c1d904ca0b5c336813512323d2c0e1875103920714279859d207a06ec22f80b7021211c42108131131204540ce413589e6335449f85f909020e2415e849e8227142404840af85ae2462048c11303e2044c05782d701220c841a8864d0436151a089c0af026a0244191832105b6044c0f0843f0e6215120d0c3630dc1044e16b85130c5e0af40e4803b06a2269c0fa81b71a12005c02781130992170209ac2db0b3d02be16d813481230b6c14f82d7066200ec14d80af147a36f409a83210b3e)))) (q (q (q (ReplayFast.packedGroup 6 0x3667288e530a7202a402b9029023a1a1c2e1816d027e0172038c00107ee0ffc1018daa806f00dc7268e5300e203646aa83b711fd036606c84e91ca1036672980a900e200dc71c8e4d076614e4458865915f101c60388c070b262dba038ce55180e01c205fc5311796016a038ce531c7200dc726800107c2393c1aa842b00e2355401983b700b60ccc34084cf0d721fdc1f18e5107ee1cd2038c0371c9a13a46fe8e5109520ecc10d403780a202a46528ca70dde0d5c1c983f7017e387401b806d004603546fe80710aa636cc7f0862715be394a038c357149e0eac1d48f910e32393c25380b50846395482684d30d5a14541f3820d0f8d01b60778ef0806f02a4028835707261bbc27e8385006e02a402886ef0ad20d5c6528ca71fc215fc3b583ab1cae18a472981b3082d00de05480510dde0d5c1c981a3017e387403883f70052394c01b81f11c7216640ce8e49098213a472a806d1ca100de06c876b1cae38f4729817506ae0fdc2af8d55006200dc2c8819d0432293c72a8e51144a14bc12640379aaa38f41fb8e491ef200dc3458dab0ca6103c3868e5081b30d5c56140bf815202c602886ef00f2034c4b78357072616a405884fd029a164470b40b180a21bbc1ab83930b5203bc42340a98162394472980a9015602fc06c811d112d044625384a9074e10fc72a40d98162394405d8e52817f02c47288e53015202ac71c8539100a036472680bf06be13441978e4e81b302c47288e53015202ac71c8539100a0d5c05fc1f11972392472b845b085219fa055c00107660ee47268d550932126c0f581f10ed602ac71e8e491cae03c471c84290bb614e45f48dab11e20fdc205845900ea393a054ce530162394405483c31c9a296c1e58d5520521a2c32980bb035e393c8238eeb0af60fdc72b842910bd02a605880a8817714e471c40a98f120ec4728848d00020f2c1e18d551c9a296c7bb803320523bac10186831c9e291c2db80a8817310640978ff88163000405887350172393405d8e4f06aa02c42468001076202fc078820301b102fe05c80bb1c9e044452d80be82230ec47268355091a1f540a980d99b5600e41fe83750ca21a2c6f980c38792355205fc521115e395205dc0b1000210c423640b9879a119c058c001086602c41c1846e816313442f5847b0e8502a61aa8374814b413470e40a39182236a041cd550772394a037c3ff0b1101760778102800301bc6d580b91aaa017472a80831ca2028c213800105c2029402f8681176e1f6470e406f80ba395471c80831ca214d421382e100de0cd2051c4cf014602a470e80b11b56050c71c40b180ba000430384cf0152138c277864d0c92332470e80a3027e38e40a08ddd01aa34fc7ab829104ee147a054c0a3027e000405288bc814738e40418e5100ba395421385351bfa028c28786710da205b2051c05d065a3952046c3ff130e1d5a02ec2e100ba38e40548e4d017e35540ea86810d0e02c42e180d91c3a02ec02e8f99018636ac71c80d91c3a05046ee8049000203540548e4d017e0b840418d5503aa1a0435c808d1ca2028c2678cbd1c9e0d7c13c8a5b1ead03660548e4d05c2020c05f8d5503aa1a0435c808d0002394405280d9026e343408840c3815239341708083017e35540ea86810d72023471c80011ca202940a180c31c3a393c06c8137099e32f205fc08d1c72000405280b91b56075c0548e4d0106394405c8dab011a000402e87570d1a02c405f875d1f3237f44c98e1c817f020c72880b91b5602a472687570d26170c05f8e491c7205be38e8e4a811b02a47268e3905c2020c728813f011a02fc05c8e491b560ffc3ab86930d2e170c32986dd1cae0a64725833702de14e4729408d811a387409f80a91c9a017471c82e11aaa075434086870162170c05dc16d0a5a12dc2678352811b04fc0548e4d000217ec30382e1010639440538ca5017635540ea87991f3a36ac045808d054e20547228e4f084a2a5a05dc13f0152393471c82e10106394405f80b91c9236ac01c83ff0eae02ec34986950d2e170c33e86530dba395c14c8e4b066e05bc129844b03fd075e0a188bd1c3902a602e80a90ee1030e0a380c28223133c10240bb800217ec30380a7194a083c10980ba80bb00040418e51094e017472681111aaa40a434086870d1633e42e186531ca637f48268e1d01b2075c71c4205997a393a0ebc53902da06bc09f8d0d1c9d044602e8e4d094e00040418e51014a02e46d58e391ca637f429c829d1bba044434886931f26170c826816d1c3a04fc45e4111810639443ab813f0286331c70e405d8106394402e84290ed6395a05dc2a71c89017672980bb00ba0004051804706ae3fb478f405d8176355402e8dfc818303bc083405d8106394471c853900ba1ad47c986530d960ce4666405d9c72129c17080831ca20444086829b00060c9c198805c817738e47258e530182355405f8e49066e02ec6d580831ca214e40378204818302ec6d5806f05c200b449940bb8106394405c80bb1aaa392471c8337043a394a02ec5391b21000617080831ca2000472981d71aaa0bac6d580bb1c9238e429c80c11c9a01741b1834906b6016c7258687066e37da1b1cca5194e10a42128e571c9e12b4257840b101d0d6e02e82eb1b560304726804d1ca6075c6aa8e390106394429c80bb1c92) (ReplayFast.packedGroup 6 0x35546f986830332039424686870bd21e5c1e183f7049202ac1c883e108a2014c2538089099502c600780850006011c1e283e1149e02ac63585910ddd02ae1ac8c951dd50216729800f1ca2000c6ee80351c9e0fec04286910d2e1aa432980e50156355405884bf1d9607c43b58e490bb6395a058c00f0006377401a8e511ca6393c1fd80ab1aaa011c24680850d2e194c212807f08aa14bc72a8357078a3e441cb83930b2616a43da890681570ee43cb400f9ca23934007806f8766394a007ce511c9a000c6ee8e530eae1a44354848f0e52003c037408387620d6400183e1149e020c26c80ab142602ec6aa408387620f8452783590006020c05880b9081202fa041c3b106b20f8400080c11dd6136c04187e51ca1020e22283b10006020c5098047072503061d883e1149e0d6400184050812020c05fca130177011c63a40b99aaa02ac1d880b1080a020a058ca4f06b20f840008eeb08363324416839307223944029858d011203f2055c3b107c2000472983b91ca23adc20284df08363faa052c0031bba051c0009005053a1ab47c9852d1f921b2c64683f707fa39341e78feb1a0e395202ec05d1ca5023611d824702de392202ec0031bba032c6fe805d1aaa1b9415d86bb1c9a04b42678eb680bb000c08c8dfd1bba032c0688e4d0e521a9467c904d094e05fa016c05d005901c61fb83fb072601346d5405d86ae0f0c11683a6807340a42de81ae805b000c6ee8e4d1ca200047298dfd019238e42a282f7028e05046d58e1d02c623942a3400787962412001cdfd000e3934729802d000614b40008039004a034c70e80a500ba355401980711ca20234340868719f2170c826811108c2080c71c8f411b5501c602e8d550072034c70e80071c9a32946538071205210a43408e5719f240bc438405d8072000c00380d714c600b402e80ab00d200040018007005a151421f80d3004a02ec1d38dab0836080c77484f5017102ae01c80d701aa00946528ca708660f2476c40a581ae035401280071c9a394c6528ca707620ecc0584039800e3934729802d000600e41d983b71ca2355402180ef020e13cc52f849d08fe1d0a01cc007005a000c6528ca7007238740528d55008603bc08384f314be12742fc860714fa4082052ce39000e393401680030a5a000402b81d5023a1a1c2e18f411b5601dc0248f4b0406040429b80fe80db03bc07f40398072395472984a9000e393401680030a5a38e42a2806d1aaa00cc0ea80bf0d0e170c0b8833117b101b602183c90436297c0604039805a331a003c003000e13d424d835707863882003ce53005a000c2968357018a00e46aa83c500da12346fe8111000e39442a280ab098e086c3a9894d0a2e33e412080a4800f00e46aa83c506ae0144000806b018a00b4036800301b236ac71c800701ee32946538eb5020a28fc206830f0a7900e606c8dab018a0d5c028802d194a329c01c8e51109e3aec316806d093204141fb8d0b0cee083c2e782151dae01ec0c68028820b0f04219800108d500e606c8dab018a0d5c001803907ee0fec72784391dd60f0c18c83a68073394c1dc8df30d16194c34385c3005a000c2968455084e109472a8e4f1a1a00e470e40d9805a25042a38002818b0d5c0288e53005a000c2968001004600740638dfd018a36ac10189411ca20334088810d0d6a194c06c8d5500d62a842a2819d072d036601689411ca200041018e53000614b41dc8036819b0ec41e2812f1aa903161ab83c3017737f40698e1d018e394c001852d022204347c986cb007102c672884331db101c601680030a5a01c481485bd10bd00b60018f9f0162393471c8003027e14b40168d55006605b43658f9d00b60edc729402d805a36ac0a68e1d02a204fc00180011ca610cc1e48dfd08d603342968ca5194e101c2098e4f0a7a395426984a908561da2058c02d1b56000405880a9881e031201bc3f708160cac22a402d80063e7c05d8e1d029e38e40548d55006e39340018e53027e000401680c587822faa016c02d194a329c1fb840d010a14f43498e550b8640ca05dce3901523554016800309ee04fc29680011e821b2c3648f9d1f9237cc04283b107ee05847cf408381063942054c0a901633e7c00140a9800600dc7268e53027e14b41e780d11bfa03c471c816d0d963e4c1ab80b10222029201bce53006e37f201ccf411c7100de05484a7000600e409f852d0176021401b869281770ffc1fe8e510562393a054c039027e02a43498757010a39441fb83fd1c9e3bac26780bb018a387205dc433027e000440a8e551c720c2c061846a815304fc001852d006f170c0b68e388007000c1e38036811b016c6aa40039ca2394c05d80031caa00dc71c808d020a37f2046ce511c7202347268051006e0ec46aa80a9026e36ac08e80d8826f0004101812f87ee102c72784250ec502a671c813f1aaa394c3af8e50800737f4054813f1ca600dc1d884a9026e35540978cf9021a38e400182fa826f023472683c5006d04be1d88244815300dc054870100b903660548a73059e2102046ce531ca200dc1d880d91caa38e46fe84270a5e12a40468e1d019a1d9c39686b5027e194c0388454811b02340388c4108a9023609f814d011a36aa06cce391bfa00dc06c8d55020b01a47298e51015203bc0818105027e034c39b827f1c39)) (q (ReplayFast.packedGroup 6 0x3c6d5800d1ca214d40038e4f0856000c6ee835507f200e46aa806f01de00f41b384550e7a1cfc39385c306ea05b4070813f1176266a017c00d006a394429a80071c9e10ac0018ddd076200bc726803d06aa0fe422a873d0e4e40c4729402f876200d40078dab001a394429a80031bba00041e28d55005e033409f88f0806b001c72780351c9a003421580751ca601646aa8037000e393c03a80351c9a00342158059018500d60018ddd1bfa219c8028edb0d0e00d47e68d54806b37f40018ddd10ce40147c986cb006a05b429680410762001c72780a51b56103c23340419ca6000c6ee800d006a14c4055802f805e1d6c02d40358006377409f8147128236aa006c0071c9e000c6ee8e53001a10942168e511cae00d40208d55005e016c3408cf9009639341e083571bfa0444802404b9caa001c727800d084a39442168e57006a394c0018ddd00823554017805b0d0e170c34185b70d023f942118001091e0d541ba83f707fa0f641eb8dab1cc601dc70e8163107a02dc1118e45011a392409f8b711da638f2020c0071c9e00342128e5100060f240548e4d006f000c6ee8e53091e001c7278dfd0232032451e805d1b5500d6729800300020ec40fd8d551972006c042400d9ca6003472b803503f6355401b800f00a636aa01bc00d1cae394c01a81fb1aaa0ec40038e4f00a606ec6d584a7014a37f201ac0071c9e01d40018ddd00f239540068e570886012c72580071c9e01d40018ddd00023ca42e286c31f9219f436380351b5601dc0208037027e050404b8e1d041e058c05b823b027a392201bc0071c9e01d436186c70e3a020a01ac0031bba051c00788eb0e3a05ac1078e490662099a006c0071c9e01d40018ddd001a393401b8dab006a003c050893301573554054c11901a102860018ddd006e36ac0a38e53000e393c03a80a11aaa3ebc3728dfc81430ec4001800d1c9a00040238085823201aa01bc00d1c9a394c01b808500a63552042c001077202a47284037800e393c03a80031bba00dc03ccd55005e24ca01bc00d1c9a394c72a8001194a329c01b8e51086a1bdc4a0840f079e0c34087853d08d100de0038e4f00ea000429c86a30e56194c09f803711e101761fe876c801b001c72780751ca601646aa80031bba00340298dab07fa3654794400d9ca6012c72580071c9e01d402c8d5506aa000c6ee848f007a3ebc79488f50d521c9c7dc86c706ea0fdc1fe8dab0082238c63b813f041e1c743948e49001a087c7fe8e4480b30edc11e404b9ca639540008165009610d45df8e4500b2393402e8d55076e1a9c0ea405d8006377472980591c9a123c72a80071c9e000402e8e570ede1e346d5807907fa1db40658e1c80bb000c6ee80591c9a00f472a81650002012c21a8bbf000e393c02e86b100f201dc70e8dab07fa31c202ec0071c9e39142d08e4d000239241e981eb1c7a2dc437680a10a16002202cc04b000e393c03a80031bba213c2538f5b1bf9012e7298e55000e393c0018ddd0002394400785391b5601dc3c68e570096355401780390772016c7588e4d0d021a2c2ed804d1fca194c72480370136087c1cf820f1c8a38f40bc8ffc8097003c6d58e531ca214e472a8053000201dc3c68e5702ca001c727843f009602dc5df82391c8a392422d85db0e8216c431c8e4d0b8e0d5c1e2878680a7000c1d882ac8097001c000876f02ca2efc3e3400f800637740a3800e805b133c82b4007800602146d5804b0082001c726840b078a02aa003c05d010a36ac0258041000e395402c8e1d1ca6000c6ee80010132101c20587c11ca239341d9852f091e014c26384cd094e18cc01680b9042d014e0018ddd01961d540cc80b90e51012e0038e5507aa014a003c0031bba016470e80cb010a36ac72980b1081639340038d5501722ee2003c0b1010a36ac025809500063774729840b1c9a123c2038e5107661f0402c8e1d000e000c6ee80b9828238e2025c0031bba02146d580b1081639342038e510f820fdc02c8e1d01960004025805d012d012e0018ddd1ca6123c01e83b30082012c6aa8e3d20521a0c2db819906f2039c0cb811b10a102c60018ddd208a393421d80591c3a02146d58e530162006c02083ef1aaa133c1db8e631c7102c68228e4d010a36ac000809900bb04fc71c80031bba394c02c8e1d01960bdc02e8e5080b3016472a84df02c602c409f8f52816302c47288e53010a36ac02c8e550876137c4158e4d00063774247803d1bfa38e429c8cc480b302c47288e530006377429780b91c7205b402c86ca817302146d583d5016239440298e530a5e109c0018ddd027e238c1fb840b1c9a0ecc22a873d00b33e4c02c40b1810a36ac203843106be0fc2042ce530006377401a8e39028e02140078e550162387426f8eb71c9a123c6fe8cc50a5a28ea058ce39000637740a3805d001d02161ea80530006377401a8e530002051c2988781001e0fdc1e48dca810707c472440539ca6393c0018ddd1aaa00bc0298e510772016c3408cf900b340dc6fe40539ca6355402c805300020c6a029c0031bba00bc1fb8407080a36ac72683b700a61e5a02cc52d1ca6000c6ee8d55005e016434385e9010639341db848f098e129c1584083800204aa029c1471c71003e0018ddd001e03246fe400f8006377401a8e51001e394c04280830162) (ReplayFast.packedGroup 6 0x40c7c88996800703bc01c89b5006e00e40328597008226f42a58c071362369400180bb14c226b409a89a48083196c02040658082196c01c8da50b3200e44d089b5007226f460389b1006e02ec3d58d2a808303bc02080391b490106077859d007216644dd8715139a010401b824903c626d405d89a8808300e460380ef135d00e6603803900de01042ce859900ca09245ab8b2906de01e4336893112261b144ae4079980e00e40da80658b3a01040378593180e01945b780ad1cb5019601b80390b3a092403c826b129e00e42cc8b950b3a01bc2c98c0716de02b40324079808200e401b8c0705b628c45068a070b3a16641248a1d03c628a2020c07900720fd42fc8593180e01042ce82488083298c52d8521030a17ac1d8804108ce293c05880f31add02c605883b7076635b2058ce8d0772359a037c07905020fd42fc8593180e167403784a1187a07041d5406f807216741248c07022600e42ce82490b3201e4140800300de19b408180d480df00e42ce82490b3201e4140800307ea17e42c98c0705b602c4060806f01ab0df46f740c18b3a2dba037c10309e201bc27140b184920614290837d1d1d01e62c98c070b3a3efa032c65d16f100e62ce8c070b263efc01b83f50bf2301c16d80390cb628442cc8a2100ca16744fe406580ca286c53187ab141501960df8a050f5617ac50540398cce167414080390cb60194076803707ea17e42c98c07008201e40848593180e2dbc056407996aa01e42cc8b7c808307c4020406581da00dc1fa85f90b26301c16d80d5018216e41d587cd00ca009400d82cd054206b405884a102363f4a06acc07037503063e68065059a0a847048e0f0766383201cc593180e00e406080d50f9a2fb45f88d63076e39f206ac3f50bf200dc2cc80030c26301c098821b0a96196c13580d4818300e416d859307ea00dc13582810006184c2fc8c070b72019400085730182086c06acafb14c62b9c3858c508183000c1fa85f90b26301c1d587cd004a006c5f780b1823a313a032c3ab075a009c0e5403987ea17e42c980370b320a040018c0703e207ac02080b1007216e42d98b5f16162e443d581a48073010401c8ded00ca1eb408140b18b260b6c1a78b030ba90106606849c80730cc46f68e6f1c86010c80f8513181a38ec3718ff9093a346c6df8e3502860afa01bc0370b2600e40584037806e010405dc4f307ea17e4531866d180e40846a3859d0b320ca416481f1166a0c4a020c593008100de2c980bb167a02ec2c980371262234a01bc0bb0b26301c5ac896b08ea164c16d8a23006e0fd43098b990b32384c5c540bb8b3200dc00183f50c26164c60382db0cb62d745138b41171a11d413580bb0a9a2e7205dc2cb0b462c7c1b78a61160d02c65c0865b16fd00de07780368073197401c40378b2600da056c5410fbe303201bc0ad1389000e00180df0231000e01b800307ea17ec06f89eb0b260cf433684e4815b196c4e0404191ae196c469403781be0fd42fc80030b26335401b8b810073199c5d0403781be0fd42fc80030b26335432d865d16fd000e00180df006e0fd42fd89eb0bf234ac66a89b4806f037c603859307ea17e4001859d006e396c7df84a0806f16642ce83f50bf6037c4f585f90cda335401c80370de20a1c40680bb1206212a01cc0df07ea17e466a866d0b3217ec4f586130b2607b408c80ad101a08c441d40378b3a047c03281f1181a05840584003800600dc0708039180e245c06a88b88073123401b80e100060fd42fd80df13d6164c603859d0b32010406a80388083123448487ab0b9100de00183f50bf6037c4f58c07136216742cc89a10f5626f2001c00307ea17ec06f89eb02323692001c03708ea0104336848d00060fd42fd80df13d6184c2c9826b01c2166408c8843015a152c3c84037808219b401b80e1180e188a01bc3f50bf6037c4f58c07006d01061fa85fb01be27ac4da8041180e038432d891301aa22d2020c65b00820384060859d0b320354124891b06062482060c48d0b3a03042cc88c506fa1412020c3f50bf6037c4f589b48007035c16d80e50006010407086f88083036406b82db0081039633680d501ae0b6c10340d987ea17e406f82db19aa035c32e8a1680070b6c1fa85fb01be27ac00180d787ea17ec06f89eb05b626142fc8a3101ae23bc0708a0b19aa06e206bc2db10ea03561838d9b023901a61108bd905de0d0c25e8221023a01a45f040d394de13748109025011a3ab42c140d188c64082066c27300e103266238714818b373c07d40c380ee2a8447140c1810a227a05fc169011102ee40683b1054502e627b8aea81630bcc13440ab807625e2054c03b0d9d029616e872e814300ec357409b808a0742046ca6f0ac1021632d824881070fac72d40798f56396a03ac47b01f101c6534865b14c901be18381330695014e029893680cf2774044405d8aaa129202cc60d0ba1014e0e28a1e8097134455240418cb6281a01ec03b0d42216a01cc32511a100de32d89ae806b1834563402f80761a82007c03b0dad003627e830d012a019c50140078cd228c2001c65b1301000671c80351ca2003c6d580031c9a000400683f711e2013404d830d005e001c7278ca706ae01c41ca84fb0249003600680351ca214d40038e4f085601d43d384590d8e0ce2001c02f006a))) (q (q (ReplayFast.packedGroup 6 0x1a845d8844f1ec103b6305860f035612d40cd8bb481c701e401f83c70af616042b8804d99ce34bc65a8c59052e3d246048dd51a3e10b402640c380f2191c237846704c202f40558ce7196a0a5c60440ab810a183c0618998807f183430583c70b3d00ce0198bd5007e2ef2054c1e90156038c05440e98c1a183c1e086ee815702ac67980e78c1e15b2055c60d0c16183c30880e301d2039c05540e9979a0f1c04283b719f5039e00d829f06de215c04240e380f2228a055c60d0c16183c308801b053e0dcc0554033806600c4647407983e2038c03c40e587662f7a071c1ef023902a6308860b001e196c05440db8cc2363a03cc07901b2182c0f781f103ca2f3464480311b1e03645e68c73027e199411a40798c1e184408180d90c8a191c30586431b1e036c0f7807881b7183c308855681b31844306860b007b00f46c740d782e6305206ac60b0c2224b479b8948817302e42df85b3172903365c485d3171502e62f18b8e810b0924042818900061e12005c02b096602e4005839f012d030e2618e5a81832e4c4938fb1127502ce5c98d2314ee3ec43c540b1979e1b8a057c6fd04e6037c27e8711060e0454474840b03021b62015c4f5005600d2056c65914a9027e5ec86331372088416c809f023a20d415281df055607ac4888262813f198401d8fc500d218da04dc0131945013602685c4813301343d34013809a004a04bc5ab00560d92048c6a107d901ee32d807596ea01d43308b7680eb000c52e406d81de0044048406189ee239c2b7820a80b30254474400d81be0032026c04d0cb21984419404d80b20134400883280b3197c02687fd10020136001882f0cb620da024c32114fd007e06689b4803718ac030401994be26e200ac4f31371004600a80590032006c00f878900920dec026863b1d8a00442ca861e809b007c00a80590032006c024863108f6183c2ca835c80931f545158f770c7e20241d08048803f158c00c81e900da006402c847b09f63ccc3078631002a006c0268183003e0d7440482ed18f101b600f801b0032016400a863108f6183c2b1806d08220d74077815880db18c40f4804d8076026c1ed401f8032069c00f80870e4611ec00a860f003e2ecc3188019003601640438395009a112403a881f11e601b2026c01b09f6013403680758132027a026c47b002a183c00f8bb300b20e54515401f807600640f581e907b5006e02c801508f6306c21f801b003e0e8c026863b0c7e06547f78ce1093a3d944a1840f0fe1013623d860f0b0a3e2a00fcc1b087e183c38383a90c7e316a00dcc1b087e3c0400c8059002a18c423d860f0f120e841ce84110bfa18ec31f81951fde2aac67082371ec9006602c80150c6211ec3078019009a01d41d0801b003e029406d404d809a006478080150c62021c23d860f1456127407a86490c7e076c0c387ef031e03a203ac04d0032016439986e9068e0d5c0748029008e045a026c47b0f1216b4601874d071a01ea00fc01f00ee0bb448586088033006404f404981de10da00dc3c31455006600c878900b20054318808708f6183c024804d101201d450980b110de192400d4075809a006400a804900b2202417682d3086e01d40c58f7707a2097c154404d85a600643c480150c62021c23d863d0bfa18ec31f81db1556127454c8f4d009600444b48323064214fc29340498b2a006600c80590076021c23d80490c7a18fc224804d046607c40f783da809b0a6c02687e90022038c34280b2809b18f4107833104be08ac1198f27147a0c7417c833f1ed6114a024c0490032016400a863108f6183c5d980970c9216b42248395009a027c12f80af064208a204bc08700320b7c04b822b04be3134723409780920054404857908f6183c43b86311ffe0b0200cc04900b200642d6847b002a18f43078bb312860b7c4dc404980b20b7c2cf4019810e006404b8049015a005440480590aee1572056c0150092202404b855b0e91025e00a80490c62183c3f7404980f611ec024407b810e076c02c801508f627441ab843f1f220e5403d863b032a3fbc115823f19c2059415c407b88f6183c40482930f62025a024c63f0939006600c804904b101662cd81a9002a01ec23d805903f901ee31f8dc508f612741c085911e19012e04b80fe8037157420880190c69005616f80151456012c056807b003502b600a827b010e11ec780811d093a030c0f5840080f7012c2ef825f17b9012e16b80151385006e00a827d04ea11ec6274015802a09ec13e801b00ee02b200dc01504fa09d423d801b111e31345b4881301fe24c42fb82dd038e140200dc01504fa09ec056804b04ea09ec13e801b002a021c03d83470bee1f5c07f8a130c9208bc0f28258809709ec04385ab0352096200dc47b0f1213e42d6898b0095005613d8015010e11ec2d68093039e013c12c401580360054043847b1532192427d81d90a4628ac286851e817728f41c7806a81630dec51540ad86ae00a204fc2df17b9025e1e1809681330b5c0a24097812e03bc081849b04fa03bc081860f061218c42438025028a0b5c00e801700460acc21f81c9058205945488ed6812f0b7404f80170046007431882b3087e40e203ccc23184a193a037c4a3008e06c2032ca0f0bce2d92001c2f10005010623d8a2b0d8212c201cc0970132021c0b340378382) (ReplayFast.packedGroup 6 0xf7437e8775011216b40008193008a067c62382ff012e294a000c089009a025409d86a10536027c3cf86fd07ba01640428a3d05ba07c400480131e4e00040be808f00d2024c145826f0071024e16e8001010a0a6c73d80991c61023e79382dd014a1de201cce7b06d20dc404d40138d42016451e82dd0112023c04a8093013e1e7c04283dd0dfa1dd414d820f007201a40ef800102fa004c7338de11c4e02661b483710196026a009c17b1e7a178436d84c506e23ee40098a6d025238c2026c3dd05020164042809909fa13d427c804c8133022402c85ad1c661a8404f879f08ca021400484910c663aac4868e58812f13e47e7887c8123097c182871281130224787408b89c20022044c6a10076027c3cf857d07b9021e30c831680c314ec064403586d60212005c4f70e1e024401a81a30966025c030800b011628f40438225067e10547f88321050640243ed40878122166404881a30112021a04bc0910966068c27b80350b3a02642c780890246025a04cc1a90123158c0488acf05e2021e3878d8e810712d4042407b858619b45ee402186de008200dc4b50035019e2d684f500cd01e6043805e80ef065c147407580ea2a72006c2ff04e6064c00640758cb62a7a002c0050321019e0028ede80bf001432740598b3a016202dc0031569016653089b8809f0244044804f00b2019c1c582e480b32f64048804f007e03bc0428307011213f42d486330cb2198469889b91ce6055c38285ef1d5e186c2618a790c020af431b80af0f3d013e04880bf007e03bc04286330ad6125a026c6331a32020c48f403f81de19641634033800a0c142d680591b3e025451a8ffb1fee2b2c12c403186de0212004cf97155201ec004401b94c20212007c3731736111a004c00316e6196403a4005809e07cc002800f007e0022007c04d0c16036a004c05b0d02001400480310066003c026807903ea02142ca801b01b233dc2ed8d030002026467f877719de1b9c61f405b8066017c007401b80be006c03c86471e35006e34385d90326183430586110cd2016c00d81cd154e1dec3598077005e0b441358173051901de308860b132a196c050405b8bba33da027c079114637ea026c0310066003c02f86890cfa095432f86650c162eaa007c04d00f2182c308804f001e2f32027c04f000a00fe322860b007d013e002804d02e62ec430786110206182c5ef8f9f0145003e451800e809b001401885dd17b500ce01880090c1a182c1d88033178201345ea804f177a167c2b882971a922eb2027c3b10c1a183c019804d17aa0d5c792404d800a00cc0728bda80670014019804d1a2a349a026c033076218343078391000a002465880310c8a190c1ab8d491e4a385c6028201192500ce1d880310012183430783b5006632ac1c88d490ada1dac1fb8bf3190232ec2ed86de80670ee41da803301ce345a019c03107720ec4306860b0b3e325c2b883b9076a0ec462c86db1f92345c306860f07220fdc6458d49181100c6002807919c62f2401886870b8600cc09f807919ce1cdc63740338066001403c8ce31792002465080310d0233e43078611009a0b0c0fa804f1a3631543be8c3a809b183c308810300f219143058cd7007f0bbc570403380f205cc60f403180be01e41dc8ce680131604002803f001201e4671860d0c8e182c321859f03ba074c1d88cf719263e0c01d86891d3a19f4665822b0422093c198804c801307740e98079007e1604306860b0b3e0ec40188e9d0012016c66b8c8900661734681405b80f2191c321822b06a20136306860b0c22006c35080d48013074c2c0803f0062013474e80790c161734004404d80f2228c5ec40318c1a182c2cf83b100f200ec66b8c8900620134107821108e23302026cf830d1219f403c8cd7009a199412b40318c1a182c2cf803b191201e466b83b1006200ec026c0790bba335a018c0310c1a182c3088d231726065c128403f800a2f6c03c8bc90b02191c32181dd03a62f345de803b1d3a2f141158211007e17345f1403f8c1a182c2ed8973005e2592019c0310c1618442ed8d230c1a094402d81970d162e4c329866308b500862ca80848013105c6758c9b0422334a002c3c7006602a403c86450c1a182c2cf8571000a2f245de802117aa10cc2bd858117c62f0462c80c3052e1b6c5d6851500ee02f46ea846b17ae0fdc0048bc5047e1aac2a04021977a2f7c03c8bc90c8a1834323860f0c860e4420783f7004208cc5d680ab1916117423186911a9e3fa405b8c5904862f02002c0a9010a001464b83b7191e03a402880d6800b183430580790b3e15c42c0803f01d235240288173000a307a01fc0850c1a182c2cf85710af6160401f83b719563cb462c403f80f20132019c0a90c1a183c1e3808500662ef464b83b7191e0d5c17480d6806700fc30683c7010a16042bd84330ae2183c071803308d60e4405e80c700f22f241db8cdc8067021401f857100f200cc5e48ca1076e316466e8f6d081e1a047a18bf880670fdc01f80850ae21914306860f0c8600cc39d83a302e6001417480c7818e0edc5e082971759001660c82970009031e6558297180100ce05480851baa352401980c719560edc5e040c78ae217cc307861102ee06f436d8f6d0a2a16dc3408f7917aa2f445f18bd706aa10b400983e5018e03b4261837702e6)) (q (ReplayFast.packedGroup 6 0x13442ce85931f2100663148040802300442cc8011183610fc00c83870b221492008c0ef05be005416f8a13009603ac0088bdd060e26e452f8ac109ba3e7c04386f70122056a025ca13009e012c3ea404f802200ec3ea836706ae013c0528b12809f000460580550732013a036c3010f410176023804500ba2274021403f807e26e2029c0530a8100fe01f8bdc80a70ca4049404988ea1252012c09b126203bc033809900de03bc03380251a6100fe537809a804b0264000809b1262152c01280531e31009604d89310002152c04c803b004a026c498809904d6196c2768197007d002e3c68165001610d421d80ef0162012478d834501420d2a024c0b50c9619341a0820906762c0c3d0809d012e00ec6d685bb1b71002e0b2804916321b8c0b28b1909720c4427f800b010e34c403681a100c2049c13887650e2e0524739400b89fe059404980730052029c810800b011a298c20286cc80e701b40558f190132023c0398e72814300ec0508d3081571b5404d408f801601f404d8b7b0d9a408426e8cc708c6298c3f2808e81530264039c0170cb6020c23a802709261d147ef80730f41029e0328e6508ea01a45ee80990daa020c255849281471c0c34f84471ce501de2cd800080a7065c62b8076804b000402986eb0049028618880990f423c641328060812f068478c808100c5008e12e81e10a3a025a00ec02301c2007204fc0870a81026e00180688133037c0018b7b00d1025e27a8bc2810b0eec0424095876e0212049c4cf0a5502462678f108013138c004408f89ce0022044c51b0011021e28b800880fb13ac004407989060022028c63b0011012e028804a80e33b3c71f85650e9e1794779400180023512037c001016501b6000828880d7000406040698002363a032c00100c9014e000805280cf000416a406380020b9a030c00102a9017e0008fb080bb00046cc405980020c5202bc001082d015600083de809f00043e9404d80022d82023c001164101160008926808700044b9403f800225da01cc001175500be0008b24805300045b24027800229da012c00113c1008e00089ce803f0004517401d800224aa00bc0010d79004e2d4837f00b9003605c80cc801711f400440058c0a0472000c6750cb21984000800d0016064c1ee8005146225d42948a791e121bec7ef8bd9174e404c0ae83110496299c46e400d87ba001404f879f0dfa198453c827301be237416e81188017166c027400180020fb2002c03b007d000601780ef0d42027c3cf8775000200140f38193002d0016350809f0f3e1dd40058089061a13ec01280050ace0d9c06280c918da037c7ac8023044e057a002c08900161a842af81930026200c0c9801f15921a8404f879f0f061dd4005801d08fa002430386030bfe17e400680890a9a3f1c621808503ee015475081c30009007e044870f003d0096044801d0bfe1fe40054023803a181c00580cf0d42027c3cf8775188e159c064836718da199406f8f47127e2acc00fc6a1001602242af806c803b002c00080890abe00740f386a10026027c3cf877500162b2422b8cf50bc100760c980ef0d42027c3cf8775002f1bf4030401384be018c387806c80171a8456c809f0f3e1dd400080890c662f6400685750326079c00589b8801b122c000c00109de18ec04485ad00f2004c00689be8027003400084ef0c760f7414086a1013e1e7c3c18775011216b42a685e1188e0d9c0c985a70cca017c182830f00e9003632c80010112003431d86650cc601c40338a48801b1a8404f879f0dfa0f7413980df00b202142328dc7000213bc04485ad0c76017c1828a2d1ba500061ee86a1013e1e7c3a387110dfa1e7414d83f701120024009800d0002021c23c854d0a9e19643328925024e3be409c84d70a0e0c7c1f285150e3500061ee86a1013e1e7c37e80130e2202240068009000200446fa86a107ba027c3cf8711024e04e418886590d42022400888b90d420224008904311ed0006350809f0f3e1bf41ee801304e6037c000846500b2021400484910cb2352c456401387ba1a8404f879f002e037c63681930112004c00880010b5a199400e8a3905ae024200ec34d002e037c350801307ba027c3cf87750bc20d9c2a68c6d003e17aa00bc6a1013e1e7c3ba801d002e004c654834d0a9a1a840448011003e198452b401f8bfe11cc1ee82810d42027c3cf86fd0f3a022430c8511050a198c00f806705c5005e350809f0f3e1dd4623834c800301641ee86a1013e1e7c37e80890b5a000406f804318da09cc0c98013002e0c3407880ba802f1a84044809f0f3e1bf41ee800101be09cc0098c6d032601641408775002e00761b385e10699005e27c8043002e0b7424e81df0f89005e1b6802680271a8404f879f08ca01640428009092202b2000c059011216b42af80010046005c0128013072e007451e885900d63aac053820d045d007600986a100b2000401280890abe005c1cb82fd0039009e2d680bb147a1934755401d85ba077c46c82b70e120372009c001003a008c27c806e8003015c02c80850d42027c3d1867b0112157c0008367008e004c0138397002201a41de40138d42027c3cf87750bc2119402c8085001212440448eff013e1e8c33d85ad002213e4486806900520efc222807c80031a8404f879f08ca016404280090922) (q (ReplayFast.packedGroup 5 0x147df836080231674000400380060002007c5930001002e000800309e62ad2004c05b00032f7400080091372026c00284dd0112034a004c001137213cc00280230136003c3d2400181de0004696800880030184004865b007e0a045ee89b91ce6068400a800b1e3200440098001004a065c01080708027049c23b826d006a1afc37d874513f225141468495005e01fc0c9836709ea16a4009401180122f744dc80170cb6002c78c803b007e0a0400a81a11ce609b403e8011015600a403280a7036e11d427f893b0926150c0c981970e961114000867b0d1e006401785a900960d9c04240178012196c01f828117ba013c73989b90342005478c8e370e061a6c34f801b00c627e4008801708ea0124051801c803713d400d80290a8213fc3c98086801f353402940099372003c7398bdd013213d40778d23006600ac2d48043004e002418381570bde3abc3d087050c0201440fc85030296096c1b3831115960af2004cbdd0b52009c015804301de348c27a80991ce60114004803b14c2007c09380350d7e1bec3a289450b9638fc03f819306ce004e20f8013065200b200fcbdd003e010c7398039013e02a2004c0270056010c27a809904e61bec7ef801b009a00d403c80870f42048400440359fbe049c036401b813209cc381869f08ea006c2494033801e03bc5ee8e73006a009c019804d0002348c1368037007a002c36a808300d500de23a809904e61c0c34f8a6100621252019c0011a460264019830700f6010c02f80270f4207e40ae8c4904b500d600080ef1a462f7404c8e73004e00d453a807b010e052c5308030806b2f7427a8025006a0e840438040806b2f7473984f5004e03bc23b8c83008a049c691809909aa292c3b0803b0dfe002c01b400f81de2f74005800f13722f7404d80230086348c0238e730cda1464022805d0102166c01a89910b220abc02b8dc2801f2f7404c8e73008e000402c804f01de348c02f800f1d9e0e6a027c00b17b9012e25285490aa61e8429982b500cd01260708048808301e4335808a801f0dcc1468ecf0e061a7c007402385de026a00ec0770069006601a8402802b0074732401180fa027a005c9310135001600a80050096002c23384f30b49002e005801900d1002e27c801917ba00444dc85411636034449887af0046002c5334015a0420102002c10b00322f7400c806905de00640258069002a26e42a382a50009005600c8014809700640208b6b0b2a00945ee4037806e0002020c019137100de02f8d231dda007a00cc0370b3a164c00c40378b32167401b80410b1500de619859d01de18a47bb8593006d010623d86290962) (ReplayFast.packedGroup 3 0x180010022003c003800500261f32003c01300221114007800916de1512001c0031115000617a8000800b000c002800701de00341628d5c800f0014006803b000e197c002c0010b26000460380050022002c006803b00062fb45b783ad1d2e3a5414a8656800b000400180110016166455f80131f7e001474580311ba5004e6038000801700440008c07000601d40418dd30016151c004400d8002167400085930002001400a8fdd1d06004c7df8e790b320032009c0011866004a00ac001002602d461983ac801b003401881a48027000400780131abe301c08440138002003c74080951cf2301c7df40058016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31264 : (runProg 6 (evenMask 217) (s31264,get4 s31264 0) p31264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h8 h12 h15 h23 h64 h75 h80 h84 h93 h99 h108 h116 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s31264 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4467 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1049 u23 23),(R Z5461 u120 120),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6070,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),(R (R Z7253 u75 75) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R (R (R Z4822 u12 12) u93 93) u117 117),Z267,Z267⟩,⟨Z1288,Z5591,Z1288,Z1288⟩,⟨(R u121 Z2119 121),Z6350,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7759 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z488,Z4989,Z488,Z488⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5697 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2402,Z6560,Z2402,Z2402⟩,Z3568⟩,⟨⟨(R u65 Z843 65),(R Z5324 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5846 u127 127),Z1746,Z1746⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6892,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4672 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1107,(R Z5498 u127 127),Z1107,Z1107⟩,⟨Z1976,Z6128,Z1976,Z1976⟩,⟨(R u57 Z3031 57),(R Z7328 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R Z4849 u12 12),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23),(R (R (R (R u7 (R Z317 u3 3) 7) u8 8) u15 15) u23 23)⟩,⟨Z1349,Z5625,Z1349,Z1349⟩,⟨(R Z2186 u108 108),Z6406,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3388⟩,⟨⟨Z599,(R Z5044 u120 120),Z599,Z599⟩,⟨Z1584,(R Z5750 u120 120),Z1584,Z1584⟩,⟨(R Z2448 u127 127),(R Z6660 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3613⟩,⟨⟨(R u84 Z894 84),(R Z5362 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u99 Z1799 99),(R (R Z5867 u120 120) u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2735,(R Z6934 u80 80),Z2735,Z2735⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4744 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1171 71),(R Z5516 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6196 u75 75),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u126 Z3199 126),(R Z7518 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4882 u12 12) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u75 75),(R Z5643 u117 117),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2254,Z6454,Z2254,Z2254⟩,Z3454⟩,⟨⟨Z653,(R (R Z5234 u93 93) u127 127),Z653,Z653⟩,⟨Z1633,(R Z5782 u127 127),Z1633,Z1633⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6750 u75 75),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3694⟩,⟨⟨(R (R Z943 u3 3) u23 23),(R Z5409 u120 120),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R u99 Z1845 99),Z5978,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2837,Z7008,Z2837,Z2837⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4796 u12 12) u120 120),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1220 84),(R (R Z5563 u93 93) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2067,Z6276,Z2067,Z2067⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7623 u108 108),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z459,(R Z4923 u93 93),Z459,Z459⟩,⟨Z1430,Z5665,Z1430,Z1430⟩,⟨Z2342,Z6512,Z2342,Z2342⟩,Z3505⟩,⟨⟨(R u71 Z745 71),(R Z5291 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5814 u120 120),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6844 u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3737⟩,⟨⟨(R u84 Z1007 84),(R Z5429 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,Z6020,Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z7108,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4580 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5471,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1955,(R Z6086 u108 108),Z1955,Z1955⟩,⟨(R u121 Z2964 121),(R Z7271 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z271 u8 8),(R Z4830 u12 12),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5598,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2126 121),Z6362,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7787 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z492,(R Z5001 u127 127),Z492,Z492⟩,⟨(R u126 Z1544 126),(R (R Z5702 u117 117) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,Z6580,Z2413,Z2413⟩,Z3581⟩,⟨⟨(R u65 Z851 65),Z5341,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1753,(R Z5853 u117 117),Z1753,Z1753⟩,⟨(R u99 Z2658 99),(R Z6897 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4712 u117 117) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1123,(R (R Z5503 u117 117) u120 120),Z1123,Z1123⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z7334,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4865 u12 12) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R Z5629 u120 120),Z1368,Z1368⟩,⟨Z2196,Z6416,Z2196,Z2196⟩,Z3415⟩,⟨⟨Z618,(R (R Z5055 u120 120) u127 127),Z618,Z618⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5758 u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6680,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3641⟩,⟨⟨(R u84 Z903 84),(R Z5379 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5871 u117 117) u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u126 Z2815 126),(R Z6955 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4749 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1177,(R (R Z5520 u93 93) u127 127),Z1177,Z1177⟩,⟨Z2036,(R Z6224 u75 75),Z2036,Z2036⟩,⟨(R u126 Z3207 126),Z7578,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4888 u12 12) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1401,(R (R Z5647 u117 117) u120 120),Z1401,Z1401⟩,⟨(R Z2265 u12 12),Z6472,(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3470⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5245,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1654 u128 128),(R (R Z5787 u120 120) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2507,Z6767,Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u84 Z952 84),(R (R Z5414 u117 117) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1851 99),Z5986,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2849 u23 23),Z7058,(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4803 u12 12),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,(R (R Z5571 u93 93) u127 127),Z1235,Z1235⟩,⟨Z2078,(R Z6296 u80 80),Z2078,Z2078⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7648 u108 108),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z470,Z4958,Z470,Z470⟩,⟨(R u84 Z1434 84),Z5672,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2347,Z6524,Z2347,Z2347⟩,Z3522⟩,⟨⟨Z774,(R Z5303 u117 117),Z774,Z774⟩,⟨Z1715,Z5821,Z1715,Z1715⟩,⟨(R u116 Z2589 116),(R Z6870 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3752⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z5433,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1897,Z6032,Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7132,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4620 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R Z5480 u127 127),Z1077,Z1077⟩,⟨Z1965,Z6108,Z1965,Z1965⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7293 u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z290,(R Z4838 u12 12),Z290,Z290⟩,⟨Z1322,Z5609,Z1322,Z1322⟩,⟨(R (R Z2157 u46 46) u58 58),Z6380,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,Z7836,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5022,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1553,(R Z5707 u127 127),Z1553,Z1553⟩,⟨(R Z2425 u15 15),Z6600,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3591⟩,⟨⟨Z859,(R Z5348 u117 117),Z859,Z859⟩,⟨Z1759,(R (R Z5859 u117 117) u127 127),Z1759,Z1759⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6903 u75 75),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4724 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R Z5507 u120 120) u127 127),Z1127,Z1127⟩,⟨(R u71 Z2007 71),(R Z6172 u75 75),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3060 121),(R Z7358 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4869 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1376,Z5633,Z1376,Z1376⟩,⟨(R (R Z2238 u75 75) u108 108),Z6430,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,Z3427⟩,⟨⟨(R Z625 u15 15),Z5209,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1606,(R Z5771 u120 120),Z1606,Z1606⟩,⟨Z2461,(R Z6700 u108 108),Z2461,Z2461⟩,Z3663⟩,⟨⟨Z907,(R Z5389 u127 127),Z907,Z907⟩,⟨Z1818,Z5958,Z1818,Z1818⟩,⟨Z2825,Z6977,Z2825,Z2825⟩,(R (R Z3996 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4774 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R Z5538 u93 93) u117 117),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2044,Z6244,Z2044,Z2044⟩,⟨(R u64 Z3219 64),Z7592,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4893 u12 12) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1419 u12 12) u20 20),(R (R Z5651 u120 120) u127 127),(R (R Z1419 u12 12) u20 20),(R (R Z1419 u12 12) u20 20)⟩,⟨Z2308,Z6484,Z2308,Z2308⟩,Z3475⟩,⟨⟨Z695,(R Z5255 u120 120),Z695,Z695⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5799 u120 120),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2518 57),(R Z6775 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u84 Z999 84),(R Z5418 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 Z1860 116),Z5994,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7070 u80 80),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4809 u12 12) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u120 120),(R Z6308 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3319,Z7704,Z3319,Z3319⟩⟩,⟨⟨Z479,(R Z4966 u93 93),Z479,Z479⟩,⟨(R u84 Z1438 84),(R Z5679 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2384 126),Z6536,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3545⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R (R Z5309 u117 117) u127 127),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1728,(R (R Z5834 u117 117) u127 127),Z1728,Z1728⟩,⟨Z2613,(R Z6884 u75 75),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z5438,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1920 u117 117),Z6048,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2952 121),Z7158,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5492,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1972,Z6118,Z1972,Z1972⟩,⟨(R u57 Z3021 57),(R Z7316 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z295,(R Z4843 u12 12),Z295,Z295⟩,⟨Z1340,(R Z5616 u127 127),Z1340,Z1340⟩,⟨Z2171,Z6392,Z2171,Z2171⟩,Z3382⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5035 u127 127),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1566,(R Z5731 u127 127),Z1566,Z1566⟩,⟨Z2429,Z6620,Z2429,Z2429⟩,Z3596⟩,⟨⟨Z884,Z5353,Z884,Z884⟩,⟨Z1763,(R (R Z5863 u117 117) u120 120),Z1763,Z1763⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6920,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4732 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z5512 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6188 u75 75),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7413 u80 80),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4875 u12 12) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1389,(R Z5637 u127 127),Z1389,Z1389⟩,⟨Z2247,Z6440,Z2247,Z2247⟩,Z3443⟩,⟨⟨(R Z649 u93 93),(R Z5221 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u64 Z1615 64),(R Z5778 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2472,Z6732,Z2472,Z2472⟩,Z3689⟩,⟨⟨Z917,(R Z5402 u127 127),Z917,Z917⟩,⟨Z1836,Z5968,Z1836,Z1836⟩,⟨Z2830,Z6995,Z2830,Z2830⟩,Z4064⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4787 u12 12),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1209 84),(R (R Z5558 u93 93) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2054 u8 8),Z6256,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7602,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1426,(R Z5660 u120 120),Z1426,Z1426⟩,⟨Z2323,Z6496,Z2323,Z2323⟩,Z3498⟩,⟨⟨(R Z701 u80 80),Z5270,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5808 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6813,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3729⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R Z5425 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1874,Z6008,Z1874,Z1874⟩,⟨(R u64 Z2887 64),Z7085,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4336⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4816 u12 12) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5585 u93 93) u120 120) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z6328 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,Z7743,Z3324,Z3324⟩⟩,⟨⟨Z484,Z4983,Z484,Z484⟩,⟨Z1464,Z5691,Z1464,Z1464⟩,⟨(R u126 Z2391 126),Z6552,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨(R u1 Z817 1),Z5316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1738,(R Z5840 u120 120),Z1738,Z1738⟩,⟨(R u116 Z2643 116),Z6888,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩,⟨⟨Z1032,(R Z5442 u127 127),Z1032,Z1032⟩,⟨Z1925,Z6058,Z1925,Z1925⟩,⟨(R u121 Z2956 121),(R (R Z7184 u75 75) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4440⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4468 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1070 u93 93),Z5462,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6080,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),(R Z7262 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4824 u12 12) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1290,(R Z5595 u120 120),Z1290,Z1290⟩,⟨(R u121 Z2121 121),Z6352,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,Z7762,Z3352,Z3352⟩⟩,⟨⟨Z489,(R Z4990 u127 127),Z489,Z489⟩,⟨(R u126 Z1539 126),(R Z5698 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2404,Z6566,Z2404,Z2404⟩,Z3569⟩,⟨⟨(R u65 Z845 65),Z5325,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5850 u120 120),Z1749,Z1749⟩,⟨(R u99 Z2651 99),Z6893,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4684 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z5500 u120 120),Z1108,Z1108⟩,⟨Z1977,Z6130,Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z7329,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4861 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1351,Z5626,Z1351,Z1351⟩,⟨Z2187,Z6408,Z2187,Z2187⟩,Z3390⟩,⟨⟨Z605,(R Z5046 u127 127),Z605,Z605⟩,⟨Z1585,(R (R Z5751 u120 120) u127 127),Z1585,Z1585⟩,⟨Z2449,Z6664,Z2449,Z2449⟩,Z3620⟩,⟨⟨Z895,Z5371,Z895,Z895⟩,⟨(R u99 Z1805 99),(R Z5868 u127 127),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6936 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4745 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1172 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),(R Z6200 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3204 126),Z7530,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4884 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1394,(R Z5644 u120 120),Z1394,Z1394⟩,⟨Z2256,Z6456,Z2256,Z2256⟩,Z3456⟩,⟨⟨Z654,Z5239,Z654,Z654⟩,⟨Z1634,(R (R Z5783 u117 117) u120 120),Z1634,Z1634⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z6760 u75 75) u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3696⟩,⟨⟨(R u84 Z945 84),Z5410,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5980,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨Z2839,Z7015,Z2839,Z2839⟩,Z4196⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4797 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1222,(R (R Z5565 u93 93) u127 127),Z1222,Z1222⟩,⟨Z2071,(R Z6280 u108 108),Z2071,Z2071⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7639 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z461 u12 12),Z4924,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1431 84),(R Z5669 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2344,Z6514,Z2344,Z2344⟩,Z3517⟩,⟨⟨(R u71 Z746 71),Z5296,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R (R Z5815 u120 120) u127 127),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6847,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u84 Z1008 84),(R (R Z5430 u93 93) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1893,Z6026,Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z7118,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4584,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5472 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1957,Z6092,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7283 u75 75) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z287,(R (R Z4835 u12 12) u120 120),Z287,Z287⟩,⟨(R (R Z1311 u30 30) u58 58),Z5601,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),Z6364,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7808 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5012,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u126 Z1545 126),(R (R Z5704 u117 117) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2415,Z6584,Z2415,Z2415⟩,Z3585⟩,⟨⟨(R u65 Z853 65),Z5342,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1755,(R Z5854 u120 120),Z1755,Z1755⟩,⟨(R u99 Z2659 99),Z6898,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3824⟩⟩,⟨⟨⟨Z35,(R Z4716 u117 117),Z35,Z35⟩,⟨Z1124,(R Z5504 u117 117),Z1124,Z1124⟩,⟨(R u7 Z1992 7),Z6152,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),Z7340,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4866 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨(R Z2210 u35 35),Z6418,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3422⟩,⟨⟨(R Z620 u15 15),(R Z5056 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5759,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6688,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3656⟩,⟨⟨(R u84 Z904 84),Z5380,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R (R Z5872 u120 120) u127 127),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u126 Z2816 126),Z6961,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4750 u12 12) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R (R Z5531 u93 93) u127 127),Z1182,Z1182⟩,⟨Z2038,(R Z6232 u75 75),Z2038,Z2038⟩,⟨(R u126 Z3208 126),Z7588,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4889 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1407,(R Z5648 u117 117),Z1407,Z1407⟩,⟨(R Z2267 u12 12),Z6474,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3471⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5246 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5788 u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),Z6768,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R Z969 u67 67),(R Z5415 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5988,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R Z2850 u23 23),Z7060,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z4804 u12 12),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u57 Z1239 57),(R (R Z5576 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2079 u120 120),(R Z6300 u80 80),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7659,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z473,(R Z4962 u117 117),Z473,Z473⟩,⟨(R u84 Z1435 84),Z5673,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),Z6530,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5304 u120 120),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1723,(R Z5822 u127 127),Z1723,Z1723⟩,⟨(R u116 Z2598 116),(R Z6874 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3754⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5435,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1899,(R Z6036 u75 75),Z1899,Z1899⟩,⟨(R u121 Z2949 121),(R Z7133 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z4624,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1079,(R Z5484 u117 117),Z1079,Z1079⟩,⟨Z1966,(R Z6112 u80 80),Z1966,Z1966⟩,⟨Z3018,(R Z7295 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z292,(R Z4839 u12 12),Z292,Z292⟩,⟨Z1336,Z5610,Z1336,Z1336⟩,⟨(R (R Z2159 u46 46) u58 58),Z6382,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,(R Z7837 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z5026 u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨Z1554,(R Z5714 u120 120),Z1554,Z1554⟩,⟨(R Z2426 u15 15),Z6608,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3593⟩,⟨⟨Z864,(R Z5349 u120 120),Z864,Z864⟩,⟨Z1760,(R Z5860 u120 120),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6905 u75 75),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4727 u120 120) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R Z5508 u127 127),Z1128,Z1128⟩,⟨(R u99 (R u71 Z2010 71) 99),(R (R Z6176 u75 75) u80 80),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z3071,Z7359,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z331 71),(R Z4871 u12 12),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,(R Z5634 u117 117),Z1378,Z1378⟩,⟨Z2243,Z6432,Z2243,Z2243⟩,Z3428⟩,⟨⟨Z629,(R Z5218 u117 117),Z629,Z629⟩,⟨Z1611,Z5772,Z1611,Z1611⟩,⟨(R u64 Z2462 64),Z6708,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3670⟩,⟨⟨Z908,(R Z5394 u120 120),Z908,Z908⟩,⟨Z1829,Z5960,Z1829,Z1829⟩,⟨Z2826,(R Z6978 u108 108),Z2826,Z2826⟩,(R (R Z4036 u12 12) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4775 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1206 u8 8) u23 23),(R (R Z5547 u93 93) u117 117),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨Z2047,Z6248,Z2047,Z2047⟩,⟨(R u64 Z3220 64),(R Z7593 u108 108),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4895 u12 12) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1421,(R Z5652 u127 127),Z1421,Z1421⟩,⟨Z2310,Z6490,Z2310,Z2310⟩,Z3488⟩,⟨⟨Z696,Z5256,Z696,Z696⟩,⟨Z1659,Z5800,Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R (R Z6789 u80 80) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5419 u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1863 116),Z5996,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7072 u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z4308⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4811 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1254 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,(R Z6310 u80 80),Z2083,Z2083⟩,⟨Z3320,Z7738,Z3320,Z3320⟩⟩,⟨⟨Z480,(R Z4968 u93 93),Z480,Z480⟩,⟨Z1439,Z5680,Z1439,Z1439⟩,⟨(R u126 Z2386 126),Z6538,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3546⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5310 u120 120),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1729,(R Z5835 u120 120),Z1729,Z1729⟩,⟨Z2626,Z6885,Z2626,Z2626⟩,Z3775⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5439 u117 117),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1921 u117 117),Z6050,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7174 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4412 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4648 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5493 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1973,Z6120,Z1973,Z1973⟩,⟨(R u57 Z3022 57),Z7320,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z296,(R (R Z4846 u12 12) u120 120),Z296,Z296⟩,⟨Z1341,Z5617,Z1341,Z1341⟩,⟨Z2180,Z6398,Z2180,Z2180⟩,Z3384⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z5039 u120 120),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R (R Z1574 u15 15) u23 23),Z5736,(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨Z2431,Z6628,Z2431,Z2431⟩,Z3608⟩,⟨⟨(R Z885 u20 20),Z5356,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1764,(R Z5864 u117 117),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6922,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4734 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1165 71),(R Z5513 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z6190 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7452 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4876 u12 12),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u75 75),(R Z5640 u120 120),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2248,Z6446,Z2248,Z2248⟩,Z3445⟩,⟨⟨(R Z650 u93 93),(R Z5222 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u64 Z1616 64),(R Z5779 u117 117),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u64 Z2473 64),Z6738,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3690⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5405 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5972 u80 80),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨Z2831,Z6996,Z2831,Z2831⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z4793 u12 12),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1210,(R Z5559 u93 93),Z1210,Z1210⟩,⟨(R Z2055 u8 8),Z6260,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7604,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4901 u12 12) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨Z2330,Z6500,Z2330,Z2330⟩,Z3500⟩,⟨⟨(R Z702 u80 80),Z5275,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1694 65),Z5809,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R Z6814 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3732⟩,⟨⟨(R u84 Z1004 84),(R Z5426 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,Z6010,Z1876,Z1876⟩,⟨Z2888,(R Z7091 u108 108),Z2888,Z2888⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4817 u12 12) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z5586 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z6332 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3325,(R Z7744 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z485,Z4984,Z485,Z485⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5692 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6554 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3563⟩,⟨⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1740,Z5841,Z1740,Z1740⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6889,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3783⟩,⟨⟨(R Z1044 u23 23),(R Z5451 u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1928,Z6060,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R Z7185 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4455 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4487,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1071 u93 93) u117 117),(R Z5463 u127 127),(R (R Z1071 u93 93) u117 117),(R (R Z1071 u93 93) u117 117)⟩,⟨Z1951,Z6082,Z1951,Z1951⟩,⟨(R u121 Z2962 121),(R Z7264 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4825 u12 12) u93 93) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1296,Z5596,Z1296,Z1296⟩,⟨(R u121 Z2123 121),Z6356,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7765 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z490,Z4992,Z490,Z490⟩,⟨(R u126 Z1541 126),(R Z5699 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2407,Z6568,Z2407,Z2407⟩,Z3570⟩,⟨⟨(R u65 Z847 65),(R Z5326 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R (R Z5851 u120 120) u127 127),Z1750,Z1750⟩,⟨(R u99 Z2655 99),Z6895,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z5501,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6132,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),Z7331,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4862 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1358,Z5627,Z1358,Z1358⟩,⟨(R Z2188 u108 108),Z6410,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3412⟩,⟨⟨Z606,(R (R Z5053 u117 117) u127 127),Z606,Z606⟩,⟨(R Z1600 u93 93),(R Z5752 u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2450 u127 127),Z6672,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3633⟩,⟨⟨(R u84 Z901 84),(R Z5372 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u99 Z1808 99),(R (R Z5869 u117 117) u120 120),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6938 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4746 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1174 71),(R (R Z5518 u93 93) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,(R Z6212 u75 75),Z2030,Z2030⟩,⟨(R u126 Z3205 126),Z7568,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4886 u12 12) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1395,Z5645,Z1395,Z1395⟩,⟨Z2259,Z6460,Z2259,Z2259⟩,Z3458⟩,⟨⟨Z657,(R Z5243 u117 117),Z657,Z657⟩,⟨Z1637,(R (R Z5785 u117 117) u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6765,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3707⟩,⟨⟨(R u84 Z948 84),(R Z5411 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1848 99),Z5982,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2842,Z7054,Z2842,Z2842⟩,Z4224⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4798 u12 12) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1225 84),(R (R Z5569 u93 93) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2074,Z6284,Z2074,Z2074⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7643,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4933 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1432,Z5670,Z1432,Z1432⟩,⟨Z2345,Z6516,Z2345,Z2345⟩,Z3519⟩,⟨⟨(R u71 Z751 71),(R Z5300 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5816 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6859 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3741⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z5431,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1894,Z6028,Z1894,Z1894⟩,⟨(R u57 Z2946 57),(R Z7124 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5478 u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1962,Z6100,Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7286 u75 75),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z288,(R Z4836 u12 12),Z288,Z288⟩,⟨(R (R Z1313 u30 30) u58 58),Z5606,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨Z3372,Z7809,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5014,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5705 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2418,(R Z6588 u108 108),Z2418,Z2418⟩,Z3586⟩,⟨⟨(R u65 Z854 65),Z5345,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1756,(R Z5856 u127 127),Z1756,Z1756⟩,⟨(R u116 Z2694 116),Z6900,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4720 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1125,(R (R Z5505 u117 117) u127 127),Z1125,Z1125⟩,⟨(R u7 Z1993 7),Z6160,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z7342,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4867 u12 12) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R Z5631 u127 127),Z1372,Z1372⟩,⟨(R u99 Z2226 99),Z6420,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3424⟩,⟨⟨(R Z621 u15 15),Z5206,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1604 u127 127),(R Z5760 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,(R Z6692 u108 108),Z2454,Z2454⟩,Z3658⟩,⟨⟨(R u84 Z905 84),(R Z5381 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5954,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u126 Z2818 126),Z6972,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z3976 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4768 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1197,(R Z5532 u93 93),Z1197,Z1197⟩,⟨Z2041,(R Z6236 u80 80),Z2041,Z2041⟩,⟨(R u126 Z3209 126),Z7589,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4891 u12 12) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5649 u117 117) u127 127),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨(R Z2268 u12 12),Z6476,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3472⟩,⟨⟨Z683,Z5248,Z683,Z683⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5793 u120 120),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u57 Z2512 57),Z6769,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u84 Z997 84),(R (R Z5416 u120 120) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1856 116),Z5990,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7067,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z4248⟩⟩,⟨⟨⟨Z194,(R Z4806 u12 12),Z194,Z194⟩,⟨(R u57 Z1242 57),(R (R Z5577 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2080 u120 120),(R Z6304 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,(R Z7693 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z476,(R Z4963 u120 120),Z476,Z476⟩,⟨Z1436,(R Z5677 u120 120),Z1436,Z1436⟩,⟨(R u126 Z2380 126),Z6532,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),Z5305,(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1724,(R Z5829 u120 120),Z1724,Z1724⟩,⟨(R u116 Z2602 116),Z6875,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3756⟩,⟨⟨(R u84 Z1013 84),Z5436,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1908,Z6040,Z1908,Z1908⟩,⟨(R u121 Z2950 121),Z7136,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4636 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R Z5487 u127 127),Z1082,Z1082⟩,⟨Z1968,Z6114,Z1968,Z1968⟩,⟨(R u57 Z3019 57),(R Z7297 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z293,(R Z4840 u12 12),Z293,Z293⟩,⟨Z1337,(R Z5614 u120 120),Z1337,Z1337⟩,⟨(R (R Z2161 u46 46) u58 58),Z6384,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z7843 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5027,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1557,Z5715,Z1557,Z1557⟩,⟨(R Z2427 u15 15),Z6610,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3594⟩,⟨⟨Z873,Z5350,Z873,Z873⟩,⟨Z1761,(R (R Z5861 u120 120) u127 127),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6906 u75 75),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4728 u120 120) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R Z5509 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),(R Z6180 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u64 Z3090 64),Z7361,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4873 u12 12) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1385,(R Z5635 u120 120),Z1385,Z1385⟩,⟨Z2244,(R Z6434 u108 108),Z2244,Z2244⟩,Z3430⟩,⟨⟨(R Z646 u93 93),(R Z5219 u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1612,(R Z5773 u127 127),Z1612,Z1612⟩,⟨Z2463,Z6713,Z2463,Z2463⟩,Z3672⟩,⟨⟨Z909,(R Z5400 u120 120),Z909,Z909⟩,⟨Z1831,(R Z5962 u75 75),Z1831,Z1831⟩,⟨Z2827,(R Z6988 u108 108),Z2827,Z2827⟩,(R Z4044 u12 12)⟩⟩,⟨⟨⟨Z87,(R Z4778 u12 12),Z87,Z87⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R Z5550 u93 93) u127 127),(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z2052 u8 8),Z6250,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u64 Z3221 64),Z7594,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4896 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1422 84),Z5655,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6492,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R Z699 u80 80),(R Z5257 u127 127),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1666 1),(R Z5801 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6808,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3726⟩,⟨⟨(R u84 Z1001 84),(R Z5421 u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7074 u80 80),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4812 u12 12) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1265 121),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),(R Z6312 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7740,Z3321,Z3321⟩⟩,⟨⟨Z481,(R Z4971 u93 93),Z481,Z481⟩,⟨(R u84 Z1440 84),(R Z5686 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2388 126),Z6548,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3547⟩,⟨⟨Z811,(R (R Z5311 u120 120) u127 127),Z811,Z811⟩,⟨Z1734,(R (R Z5836 u120 120) u127 127),Z1734,Z1734⟩,⟨(R (R Z2634 u35 35) u52 52),(R Z6886 u80 80),(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3776⟩,⟨⟨(R u84 Z1017 84),(R Z5440 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u117 117),Z6052,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2954 121),(R Z7176 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4416 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4664 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1103,(R Z5496 u120 120),Z1103,Z1103⟩,⟨Z1974,Z6124,Z1974,Z1974⟩,⟨(R u57 Z3029 57),Z7322,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z297,(R Z4847 u12 12),Z297,Z297⟩,⟨Z1346,(R Z5622 u120 120),Z1346,Z1346⟩,⟨(R Z2183 u108 108),Z6400,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3385⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5040,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R (R Z1577 u15 15) u23 23),Z5741,(R (R Z1577 u15 15) u23 23),(R (R Z1577 u15 15) u23 23)⟩,⟨Z2432,Z6656,Z2432,Z2432⟩,Z3609⟩,⟨⟨(R Z887 u20 20),(R Z5360 u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u99 Z1793 99),(R (R Z5865 u117 117) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6924,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4738 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),(R Z5514 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z6192 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),Z7491,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4879 u12 12) u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1391 u75 75),Z5641,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,Z3446⟩,⟨⟨(R Z651 u93 93),(R Z5227 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1623,(R Z5780 u120 120),Z1623,Z1623⟩,⟨Z2482,(R Z6744 u108 108),Z2482,Z2482⟩,Z3691⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5407 u127 127),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5974,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨Z2833,(R Z6997 u108 108),Z2833,Z2833⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4794 u12 12),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1213 84),(R Z5561 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2058,Z6264,Z2058,Z2058⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7607,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z436 u75 75),(R (R (R Z4902 u12 12) u120 120) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u84 Z1428 84),(R Z5662 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2334,Z6502,Z2334,Z2334⟩,Z3501⟩,⟨⟨Z703,(R Z5282 u120 120),Z703,Z703⟩,⟨(R u65 Z1695 65),(R Z5810 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z6818,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3733⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5427 u93 93) u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1879,Z6012,Z1879,Z1879⟩,⟨(R u64 Z2898 64),Z7097,(R u64 Z2898 64),(R u64 Z2898 64)⟩,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4819 u12 12) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5588,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2115 121),(R Z6340 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3326,Z7747,Z3326,Z3326⟩⟩,⟨⟨Z486,(R Z4987 u117 117),Z486,Z486⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5695 u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2394 126),(R Z6556 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3564⟩,⟨⟨(R u1 Z825 1),Z5322,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1743,(R Z5842 u127 127),Z1743,Z1743⟩,⟨(R u116 Z2646 116),Z6890,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3784⟩,⟨⟨(R Z1046 u23 23),(R Z5453 u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1931,Z6064,Z1931,Z1931⟩,⟨(R u121 Z2958 121),(R Z7217 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4459 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4544 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u117 117),(R Z5470 u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1954,Z6084,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R (R Z7268 u75 75) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4828 u12 12),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1302,(R Z5597 u127 127),Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z6360,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,Z7775,Z3355,Z3355⟩⟩,⟨⟨Z491,Z5000,Z491,Z491⟩,⟨(R u126 Z1542 126),(R Z5701 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2412,Z6572,Z2412,Z2412⟩,Z3575⟩,⟨⟨(R u65 Z849 65),(R (R Z5336 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1752,(R Z5852 u127 127),Z1752,Z1752⟩,⟨(R u99 Z2656 99),Z6896,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4692 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1121,(R Z5502 u127 127),Z1121,Z1121⟩,⟨(R u7 Z1986 7),Z6136,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z7333,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4863 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1363,(R Z5628 u117 117),Z1363,Z1363⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,Z3413⟩,⟨⟨Z609,(R Z5054 u120 120),Z609,Z609⟩,⟨(R (R Z1601 u93 93) u127 127),Z5754,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),(R Z6674 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3635⟩,⟨⟨(R u84 Z902 84),Z5375,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6951,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4748 u12 12) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1175 71),(R Z5519 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2035,(R Z6216 u75 75),Z2035,Z2035⟩,⟨(R u126 Z3206 126),Z7569,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z387,(R Z4887 u12 12),Z387,Z387⟩,⟨Z1398,(R Z5646 u127 127),Z1398,Z1398⟩,⟨(R Z2264 u12 12),Z6464,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3469⟩,⟨⟨Z663,(R Z5244 u120 120),Z663,Z663⟩,⟨Z1643,(R Z5786 u120 120),Z1643,Z1643⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6766,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3708⟩,⟨⟨(R u84 Z950 84),(R (R Z5412 u117 117) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5984,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R Z2848 u23 23),Z7056,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4236⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4801 u12 12),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1232 u120 120),(R Z5570 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2077 u120 120),Z6292,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7644,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4949 u120 120),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1433,(R Z5671 u127 127),Z1433,Z1433⟩,⟨Z2346,(R Z6518 u108 108),Z2346,Z2346⟩,Z3521⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R Z5302 u127 127),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1712,(R Z5820 u120 120),Z1712,Z1712⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6860,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3750⟩,⟨⟨(R u84 Z1010 84),Z5432,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1895,Z6030,Z1895,Z1895⟩,⟨(R u57 Z2947 57),Z7129,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4608 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,Z5479,Z1076,Z1076⟩,⟨Z1963,(R Z6104 u75 75),Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7289 u75 75) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z289,(R (R Z4837 u12 12) u127 127),Z289,Z289⟩,⟨(R (R Z1314 u30 30) u58 58),Z5608,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,⟨Z3373,(R Z7812 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5019,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1547 u93 93),(R (R Z5706 u120 120) u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R Z2423 u15 15),Z6592,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3589⟩,⟨⟨(R u65 Z856 65),Z5347,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1757,(R (R Z5857 u117 117) u120 120),Z1757,Z1757⟩,⟨(R u116 Z2695 116),(R Z6901 u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4723 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R Z5506 u120 120),Z1126,Z1126⟩,⟨(R u7 Z1997 7),Z6168,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z7356,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4868 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,Z5632,Z1374,Z1374⟩,⟨(R u99 Z2232 99),Z6428,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3425⟩,⟨⟨(R Z623 u15 15),(R Z5208 u93 93),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5766,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2459,(R Z6698 u108 108),Z2459,Z2459⟩,Z3661⟩,⟨⟨(R u84 Z906 84),(R Z5387 u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5956,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6974,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z3984 u12 12)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4772 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5534 u93 93),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨Z2042,Z6240,Z2042,Z2042⟩,⟨(R (R u126 Z3210 126) u128 128),Z7591,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4892 u12 12),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1416 u20 20),(R Z5650 u120 120),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2295,(R Z6480 u108 108),Z2295,Z2295⟩,Z3473⟩,⟨⟨Z684,Z5251,Z684,Z684⟩,⟨(R (R Z1657 u80 80) u128 128),Z5794,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u57 Z2515 57),Z6770,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3715⟩,⟨⟨(R u84 Z998 84),(R Z5417 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1857,Z5992,Z1857,Z1857⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7068 u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4807 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z5580 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2081 u120 120),(R Z6306 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3318,Z7696,Z3318,Z3318⟩⟩,⟨⟨Z478,(R Z4965 u127 127),Z478,Z478⟩,⟨(R u84 Z1437 84),Z5678,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2382 126),Z6534,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R Z5307 u117 117) u120 120),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨Z1726,(R (R Z5832 u117 117) u120 120),Z1726,Z1726⟩,⟨Z2611,(R Z6878 u108 108),Z2611,Z2611⟩,Z3757⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z5437,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1919,(R Z6044 u80 80),Z1919,Z1919⟩,⟨(R u121 Z2951 121),(R Z7148 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4640 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5491 u120 120),Z1088,Z1088⟩,⟨Z1971,Z6116,Z1971,Z1971⟩,⟨(R u57 Z3020 57),(R Z7299 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,(R Z4842 u12 12),Z294,Z294⟩,⟨Z1339,Z5615,Z1339,Z1339⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6386 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R Z7845 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5028 u127 127),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1560,Z5723,Z1560,Z1560⟩,⟨Z2428,(R Z6614 u108 108),Z2428,Z2428⟩,Z3595⟩,⟨⟨Z882,(R Z5351 u127 127),Z882,Z882⟩,⟨Z1762,(R Z5862 u127 127),Z1762,Z1762⟩,⟨(R u116 Z2706 116),Z6918,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4731 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z5511 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),(R Z6184 u75 75),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3095 u52 52) u58 58),(R Z7366 u108 108),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4874 u12 12),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1388 u75 75),Z5636,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2245,(R Z6436 u108 108),Z2245,Z2245⟩,Z3441⟩,⟨⟨Z647,Z5220,Z647,Z647⟩,⟨Z1614,Z5777,Z1614,Z1614⟩,⟨(R u64 Z2464 64),(R Z6727 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3675⟩,⟨⟨Z915,Z5401,Z915,Z915⟩,⟨Z1833,(R Z5964 u75 75),Z1833,Z1833⟩,⟨Z2828,Z6993,Z2828,Z2828⟩,(R (R Z4048 u12 12) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z4781 u12 12) u120 120),Z141,Z141⟩,⟨(R (R Z1208 u8 8) u20 20),(R (R Z5556 u93 93) u120 120),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R Z2053 u8 8),Z6252,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z3231,Z7596,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4897 u12 12) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1425 84),Z5656,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6494,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R Z700 u80 80),(R Z5264 u117 117),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5804 u120 120),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2542 121),Z6810,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩,⟨⟨(R u84 Z1002 84),(R Z5423 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1873,Z6006,Z1873,Z1873⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7081 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4813 u12 12) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1270 121),(R (R Z5584 u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z6316 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7742,Z3322,Z3322⟩⟩,⟨⟨Z482,(R (R Z4978 u93 93) u127 127),Z482,Z482⟩,⟨Z1461,(R Z5690 u120 120),Z1461,Z1461⟩,⟨(R u126 Z2390 126),Z6550,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3548⟩,⟨⟨(R u1 Z814 1),(R Z5312 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1737,(R Z5837 u127 127),Z1737,Z1737⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6887,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3780⟩,⟨⟨Z1023,Z5441,Z1023,Z1023⟩,⟨Z1924,Z6056,Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z7177 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4420 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z5497,Z1105,Z1105⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u57 Z3030 57),Z7326,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z298,(R (R Z4848 u12 12) u127 127),Z298,Z298⟩,⟨Z1347,(R Z5624 u127 127),Z1347,Z1347⟩,⟨(R Z2185 u108 108),Z6404,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3386⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z5041 u127 127),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R (R Z1578 u15 15) u23 23),(R Z5746 u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨Z2434,(R Z6658 u108 108),Z2434,Z2434⟩,Z3610⟩,⟨⟨(R u84 Z891 84),Z5361,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u99 Z1796 99),(R Z5866 u120 120),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R (R u116 Z2713 116) u120 120),(R Z6932 u80 80),(R (R u116 Z2713 116) u120 120),(R (R u116 Z2713 116) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4739 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),(R Z5515 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6194 u75 75),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u126 Z3198 126),(R Z7508 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4881 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u75 75),(R Z5642 u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2253,Z6452,Z2253,Z2253⟩,Z3451⟩,⟨⟨Z652,(R (R Z5231 u93 93) u117 117),Z652,Z652⟩,⟨(R u64 Z1626 64),Z5781,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6748 u75 75),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3692⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5408 u117 117),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z1844 u52 52),Z5976,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2836,Z7000,Z2836,Z2836⟩,Z4116⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z4795 u12 12) u117 117),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u84 Z1219 84),(R (R Z5562 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2061,Z6272,Z2061,Z2061⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z7608 u108 108),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z440,(R (R Z4903 u12 12) u127 127),Z440,Z440⟩,⟨(R u84 Z1429 84),Z5663,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2336,Z6504,Z2336,Z2336⟩,Z3503⟩,⟨⟨(R Z704 u80 80),Z5283,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5813 u117 117) u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2560,Z6843,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5428 u93 93) u120 120),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1885,(R Z6014 u108 108),Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R Z7103 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4820 u12 12) u93 93),Z247,Z247⟩,⟨(R Z1282 u93 93),Z5590,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2117 121),(R Z6348 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7754,Z3328,Z3328⟩⟩,⟨⟨Z487,(R Z4988 u120 120),Z487,Z487⟩,⟨(R (R Z1471 u30 30) u61 61),Z5696,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u65 Z840 65),(R Z5323 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5844 u120 120),Z1744,Z1744⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6891,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3786⟩,⟨⟨(R Z1047 u23 23),Z5454,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1937,Z6068,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R Z7229 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31264 ok31264)
