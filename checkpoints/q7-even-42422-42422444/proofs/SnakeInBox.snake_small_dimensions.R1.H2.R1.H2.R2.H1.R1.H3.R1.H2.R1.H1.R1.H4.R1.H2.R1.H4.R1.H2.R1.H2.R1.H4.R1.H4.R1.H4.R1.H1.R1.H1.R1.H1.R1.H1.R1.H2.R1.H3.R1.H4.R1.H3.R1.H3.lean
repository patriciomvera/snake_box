import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s25490 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163071459339) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 128656552149046) (lf 125355399856260) (lf 125355399856260)) (lf 14564335817) (lf 16577781943)) (node (node (lf 7527046280383705464964) (lf 9150422815860589019164) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 981896882375311432) (lf 4228243499) (lf 4228243499)) (lf 1728707) (lf 3326231)) (node (node (lf 1252047979033116695) (lf 15301525544) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12953526455) (lf 136355147186296) (lf 12953526455) (lf 12953526455)) (lf 1585320401457250336) (lf 3178833)) (node (node (lf 1302559) (lf 981884780365135924) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 6125057707475405668378) (lf 106115557105825) (lf 106115557105825)) (lf 66527500754985) (lf 105557411561483))) (node (node (node (lf 1335443) (lf 15302492299) (lf 1335443) (lf 1335443)) (node (lf 126456052375714) (lf 1053968768856539190) (lf 126456052375714) (lf 126456052375714)) (lf 8634004080183119200394) (lf 17249001711)) (node (node (lf 1433759) (lf 128658162548764) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1053965471529566280) (lf 1450033) (lf 1450033)) (lf 1777753) (lf 3162407)) (node (node (lf 118757994446996) (lf 15302230068) (lf 118757994446996) (lf 118757994446996)) (node (lf 855787295844155546) (lf 8559955859918876213260) (lf 855787295844155546) (lf 855787295844155546)) (lf 1153045214162190496) (lf 3318163)) (node (node (lf 12819095707) (lf 128655745876020) (lf 12819095707) (lf 12819095707)) (node (lf 1728707) (lf 828753601639006240) (lf 1728707) (lf 1728707)) (lf 130857656139978) (lf 13691617291))) (node (node (node (lf 11074183301) (lf 1117012562409111563) (lf 11074183301) (lf 11074183301)) (node (lf 129204361732267) (lf 1008908577555529786) (lf 129204361732267) (lf 129204361732267)) (lf 6375989323) (lf 2105537)) (node (node (lf 14026940557) (lf 5771788328) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 128657894506592) (lf 12550856883) (lf 12550856883)) (lf 16711885001) (lf 3424565)) (node (node (lf 120409073901723) (lf 125357211877440) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 8560081960708442816524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 127558718603460) (lf 3482023)) (node (node (lf 10805813393) (lf 119852807929908) (lf 10805813393) (lf 10805813393)) (node (lf 112713432342661) (lf 828759099599880230) (lf 112713432342661) (lf 112713432342661)) (lf 909393) (lf 5771788299))) (node (node (node (lf 1269899) (lf 900805692213231644) (lf 1269899) (lf 1269899)) (node (lf 103915460059277) (lf 9150485886046581620800) (lf 103915460059277) (lf 103915460059277)) (lf 114912858317001) (lf 3244301)) (node (node (lf 12013756563) (lf 900825483422728232) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 15705342038) (lf 101717107957927) (lf 101717107957927)) (lf 53332690034775) (lf 3375425)) (node (node (lf 1279039888305586188) (lf 15704883286) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 936849887495585812) (lf 1581121) (lf 1581121)) (lf 16577798375) (lf 85765396856843)) (node (node (lf 15235063971) (lf 128658296324148) (lf 15235063971) (lf 15235063971)) (node (lf 15436726472) (lf 1044936280029069354) (lf 15436726472) (lf 15436726472)) (lf 1859795) (lf 125356540518454)))) (node (node (node (node (lf 155659) (lf 125357210992651) (lf 155659) (lf 155659)) (node (lf 56628003282983) (lf 125356540084278) (lf 56628003282983) (lf 56628003282983)) (lf 1044953874766045380) (lf 206716307161176)) (node (node (lf 253963) (lf 1026930676672823324) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 128656552296520) (lf 7449600047) (lf 7449600047)) (lf 14564352197) (lf 3277083)) (node (node (lf 100066162565266) (lf 1117012562409111592) (lf 100066162565266) (lf 100066162565266)) (node (lf 1531963) (lf 5903624713299868942348) (lf 1531963) (lf 1531963)) (lf 141302345490649) (lf 3342673)) (node (node (lf 6375612447) (lf 1116992771199516724) (lf 6375612447) (lf 6375612447)) (node (lf 7121298999747529801888) (lf 828753601236353050) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 66527500509225) (lf 123154631229480))) (node (node (node (lf 1089541) (lf 136353133035531) (lf 1089541) (lf 1089541)) (node (lf 2751782949) (lf 8265006138411358617658) (lf 2751782949) (lf 2751782949)) (lf 114912724082829) (lf 17248805055)) (node (node (lf 1187857) (lf 11543150632) (lf 1187857) (lf 1187857)) (node (lf 11215908654132681310224) (lf 1117018065336205384) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 66526963769417) (lf 3309863)) (node (node (lf 118759605141652) (lf 112162401255478) (lf 118759605141652) (lf 118759605141652)) (node (lf 12685107373) (lf 6125012663782550487052) (lf 12685107373) (lf 12685107373)) (lf 15369789635) (lf 3490145)) (node (node (lf 14966841503) (lf 981894675969933364) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 7969741127546529169444) (lf 1613893) (lf 1613893)) (lf 1071985919098699946) (lf 119858311290970))) (node (node (node (lf 4899282961) (lf 1117015860944044043) (lf 4899282961) (lf 4899282961)) (node (lf 129204361715875) (lf 1053962172055109690) (lf 129204361715875) (lf 129204361715875)) (lf 1712335) (lf 3449251)) (node (node (lf 936845490254913676) (lf 15703900200) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550824083) (lf 136354744336504) (lf 12550824083) (lf 12550824083)) (lf 1558297154224275482) (lf 3408183)) (node (node (lf 8043618172539944263818) (lf 125357748748360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372703) (lf 6125012668180596998164) (lf 106115691372703) (lf 106115691372703)) (lf 127558718357668) (lf 3408249)) (node (node (lf 123705863938193) (lf 136347495612468) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 8781442903887011250214) (lf 15369609413) (lf 15369609413)) (lf 860241) (lf 15301246987))) (node (node (node (lf 9887580933094851559428) (lf 981879287236476956) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460010125) (lf 1117004870659801152) (lf 103915460010125) (lf 103915460010125)) (lf 114912724066449) (lf 3162383)) (node (node (lf 1243008891726479364) (lf 1008916274136809512) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107859607) (lf 8486511200076538052698) (lf 101717107859607) (lf 101717107859607)) (lf 15101321423) (lf 3506497)) (node (node (lf 86322065875085) (lf 1035947772606201946) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 8781587009179482718228) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407143526567) (lf 85767678558219)) (node (node (lf 12013887651) (lf 1026922981836144694) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 8560226095687728234544) (lf 57729796874309) (lf 57729796874309)) (lf 2023543) (lf 112162668757003)))) (node (node (node (node (lf 548899) (lf 128655746490432) (lf 548899) (lf 548899)) (node (lf 10847144912192706764834) (lf 1026940574022451254) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 12175256455500754599946) (lf 141303956185273)) (node (node (lf 9961593105864873607178) (lf 1117004868243882012) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16040468655) (lf 128656282927176) (lf 16040468655) (lf 16040468655)) (lf 14497235140) (lf 3440925)) (node (node (lf 12416458903) (lf 136354743648296) (lf 12416458903) (lf 12416458903)) (node (lf 1414162721943142426) (lf 6493920523659648335884) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 141302345490593) (lf 3277145)) (node (node (lf 4228112407) (lf 125356808290356) (lf 4228112407) (lf 4228112407)) (node (lf 9445602264933327044768) (lf 7010528444612839030810) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835899593) (lf 15704612904))) (node (node (node (lf 565253) (lf 126453166162006) (lf 565253) (lf 565253)) (node (lf 3288670245) (lf 1026930678686089274) (lf 3288670245) (lf 3288670245)) (lf 936861435992506508) (lf 16040845503)) (node (node (lf 5435957261) (lf 13691617320) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 126457528238166) (lf 105564995961004) (lf 105564995961004)) (lf 16711950553) (lf 3244331)) (node (node (lf 85231410240267290920763402) (lf 128655075672118) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 7969687071156861091852) (lf 12684992669) (lf 12684992669)) (lf 15504007331) (lf 3424615)) (node (node (lf 10625612834976808796176) (lf 1117002666804314164) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 178125716103172) (lf 828759099465662500) (lf 178125716103172) (lf 178125716103172)) (lf 16040943847) (lf 126455380754443))) (node (node (node (lf 145140367032324) (lf 136354743648267) (lf 145140367032324) (lf 145140367032324)) (node (lf 8633859947400709554314) (lf 1053965470590042170) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14966972619) (lf 3178761)) (node (node (lf 1812127763) (lf 125356539822120) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 1008926169741606998) (lf 169328347856916) (lf 169328347856916)) (lf 122610245066907) (lf 3391803)) (node (node (lf 18143888236565) (lf 119860459044954) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 6272613642368306118676) (lf 105015911309487) (lf 105015911309487)) (lf 108203214782563847118798886) (lf 3506553)) (node (node (lf 8265006124671624773776) (lf 1117012562409111604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412634141899923931268) (lf 936849888703545382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1657385142991847472) (lf 136347495333899))) (node (node (node (lf 112710479126669) (lf 125354794975260) (lf 112710479126669) (lf 112710479126669)) (node (lf 846771849111306380) (lf 1026940574693539904) (lf 846771849111306380) (lf 846771849111306380)) (lf 8265082710607389065360) (lf 3293455)) (node (node (lf 10537312389) (lf 1117002666804314152) (lf 10537312389) (lf 10537312389)) (node (lf 105015642841239) (lf 128658163056730) (lf 105015642841239) (lf 105015642841239)) (lf 1008928926708908190) (lf 3227973)) (node (node (lf 103914654638229) (lf 126459139424358) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421857) (lf 6493992586751244533782) (lf 106115691421857) (lf 106115691421857)) (lf 16040911015) (lf 128653329661963)) (node (node (lf 29139809902627) (lf 1026926280371077174) (lf 29139809902627) (lf 29139809902627)) (node (lf 7047028805) (lf 8560226106682844512324) (lf 7047028805) (lf 7047028805)) (lf 7986798679) (lf 1008908577555300363)))) (node (node (node (node (lf 1597573) (lf 1035937872303685643) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 1053965470321606710) (lf 127005875298467) (lf 127005875298467)) (lf 129207314784459) (lf 1153058410315055288)) (node (node (lf 1695889) (lf 1053962170041843740) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 1053962172994633800) (lf 12819226791) (lf 12819226791)) (lf 14497120404) (lf 3211553)) (node (node (lf 14563942549) (lf 13691617332) (lf 14563942549) (lf 14563942549)) (node (lf 105015911211163) (lf 7453151215494289850380) (lf 105015911211163) (lf 105015911211163)) (lf 1153045214564909264) (lf 3440987)) (node (node (lf 10805829783) (lf 981890277923356724) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 8781415875692177211418) (lf 13624713411) (lf 13624713411)) (lf 136355080077512) (lf 100067101990966))) (node (node (node (lf 4630814725) (lf 1008926172627337306) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 125358017298490) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 140753462083774)) (node (node (lf 3288604689) (lf 136350985551912) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 125358956970074) (lf 1466419) (lf 1466419)) (lf 2040025) (lf 3260721)) (node (node (lf 120407194837147) (lf 1008908582655885370) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 6272631652368769122316) (lf 34638576148527) (lf 34638576148527)) (lf 128108474425541) (lf 3309935)) (node (node (lf 10805829789) (lf 15302492212) (lf 10805829789) (lf 10805829789)) (node (lf 125907840311491) (lf 8560081973902582349860) (lf 125907840311491) (lf 125907840311491)) (lf 16040943791) (lf 100059182432267))) (node (node (node (lf 221195) (lf 1117019160754192486) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1117018064396681274) (lf 97318390292645) (lf 97318390292645)) (lf 16040845519) (lf 3293449)) (node (node (lf 14161191059) (lf 102260353220648) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 125359358738518) (lf 34638307581975) (lf 34638307581975)) (lf 122060489244826) (lf 3162431)) (node (node (lf 10477894764999764770828) (lf 15705145516) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325087) (lf 828753600833699860) (lf 12819325087) (lf 12819325087)) (lf 15638257891) (lf 3416479)) (node (node (lf 2886000675) (lf 1117015860944044084) (lf 2886000675) (lf 2886000675)) (node (lf 15503843523) (lf 1071957877524906022) (lf 15503843523) (lf 15503843523)) (lf 1666396739890462770) (lf 864791188308672523))) (node (node (node (lf 112711552835717) (lf 1026920781068025884) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719399) (lf 128658162843712) (lf 3288719399) (lf 3288719399)) (lf 1008921229187940496) (lf 3211543)) (node (node (lf 1237015) (lf 15302492200) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 128658163105888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332689952801) (lf 3162443)) (node (node (lf 846764701413228692) (lf 136355146727544) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197744817) (lf 6272613645666841002010) (lf 141300197744817) (lf 141300197744817)) (lf 8121032807) (lf 11543863336)) (node (node (lf 125905692565637) (lf 1026930678417653814) (lf 125905692565637) (lf 125905692565637)) (lf 12101532535098593321028) (lf 16712130791) (lf 128655343173643))))) (node (node (node (node (node (lf 155653) (lf 105558888153099) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1117004869988712502) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15638077641) (lf 2039929)) (node (node (lf 253969) (lf 8043645193033766928412) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1008918480139583560) (lf 7449468971) (lf 7449468971)) (lf 1728659) (lf 3162395)) (node (node (lf 12282159251) (lf 1008926169741606952) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1117021365884354662) (lf 16711622839) (lf 16711622839)) (lf 12986944728738332016672) (lf 3211601)) (node (node (lf 2214846491) (lf 1008906378532012084) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 7453223280784909303834) (lf 106115288670369) (lf 106115288670369)) (lf 8121032777) (lf 109960491499560))) (node (node (node (lf 1597587) (lf 126457528238091) (lf 1597587) (lf 1597587)) (node (lf 126456052433063) (lf 1117021362663129142) (lf 126456052433063) (lf 126456052433063)) (lf 8634058124478226456714) (lf 17249001695)) (node (node (lf 1695903) (lf 1117018062383415324) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 9150593976835685220424) (lf 35737416622121) (lf 35737416622121)) (lf 53332287348809) (lf 3211559)) (node (node (lf 972878685320429716) (lf 126455380754484) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 846779546229620890) (lf 8781316788803793485836) (lf 846779546229620890) (lf 846779546229620890)) (lf 1859683) (lf 3375457)) (node (node (lf 14966579355) (lf 1116998268757737524) (lf 14966579355) (lf 14966579355)) (node (lf 1859779) (lf 7674593220167616217120) (lf 1859779) (lf 1859779)) (lf 130857656139946) (lf 13691617419))) (node (node (node (lf 13221666949) (lf 1117012563684425818) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431523) (lf 125356808519738) (lf 102815948431523) (lf 102815948431523)) (lf 7449731147) (lf 17249018081)) (node (node (lf 11879587985) (lf 119852807651368) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1117015866581385312) (lf 12282388643) (lf 12282388643)) (lf 1794139) (lf 3506485)) (node (node (lf 120409073868947) (lf 112163609215048) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 1044936278015803404) (lf 106115691405495) (lf 106115691405495)) (lf 127558718603428) (lf 3359091)) (node (node (lf 12953329821) (lf 15301525556) (lf 12953329821) (lf 12953329821)) (node (lf 15369576645) (lf 7674638259462424887334) (lf 15369576645) (lf 15369576645)) (lf 7449944145) (lf 119852807651339))) (node (node (node (lf 1400971) (lf 981870486713860124) (lf 1400971) (lf 1400971)) (node (lf 103915728511141) (lf 981896881838440512) (lf 103915728511141) (lf 103915728511141)) (lf 123709085573325) (lf 3260685)) (node (node (lf 14161240211) (lf 125357210992680) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 136354743648342) (lf 101717107957911) (lf 101717107957911)) (lf 52232909938767) (lf 3408193)) (node (node (lf 88521223397525) (lf 136350985551958) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 7674728321559367811092) (lf 35738356162593) (lf 35738356162593)) (lf 135805324288167) (lf 837755296490422283)) (node (node (lf 11476983971) (lf 136355146301492) (lf 11476983971) (lf 11476983971)) (node (lf 15436726466) (lf 972878686393663536) (lf 15436726466) (lf 15436726466)) (lf 1859763) (lf 1035927976698888203)))) (node (node (node (node (lf 286731) (lf 125357211607104) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1035927976699150390) (lf 56628540153895) (lf 56628540153895)) (lf 1663051) (lf 206716307046488)) (node (node (lf 385055) (lf 9150485866255372320796) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1117004871196672072) (lf 11879702699) (lf 11879702699)) (lf 14564352149) (lf 3326235)) (node (node (lf 10805764245) (lf 125359358738472) (lf 10805764245) (lf 10805764245)) (node (lf 34638576050203) (lf 6051198665889813790732) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179297) (lf 3359063)) (node (node (lf 2080595991) (lf 900822184887795764) (lf 2080595991) (lf 2080595991)) (node (lf 9445602264933595545776) (lf 7453232287984164061210) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835916005) (lf 15301148683))) (node (node (node (lf 106501) (lf 123151745466379) (lf 106501) (lf 106501)) (node (lf 3288670247) (lf 900822185827434554) (lf 3288670247) (lf 3288670247)) (lf 112713566560397) (lf 16577847519)) (node (node (lf 139277) (lf 100067101294632) (lf 139277) (lf 139277)) (node (lf 106114751783085) (lf 1117021363871088712) (lf 106114751783085) (lf 106114751783085)) (lf 1549291054346977352) (lf 3457321)) (node (node (lf 1269787) (lf 100067101556790) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 6272586616372495335436) (lf 12685107357) (lf 12685107357)) (lf 15369789603) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 1008916274136809524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459205866317692932) (lf 8560036937906308562980) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1957999) (lf 123156845821963))) (node (node (node (lf 145138219352068) (lf 126459138850827) (lf 145138219352068) (lf 145138219352068)) (node (lf 129205167055019) (lf 9150566947541339553850) (lf 129205167055019) (lf 129205167055019)) (lf 14966989007) (lf 3482023)) (node (node (lf 1204243) (lf 900819985864507432) (lf 1204243) (lf 1204243)) (node (lf 837769598262853778) (lf 128658297159782) (lf 837769598262853778) (lf 837769598262853778)) (lf 1558297154224209946) (lf 3424567)) (node (node (lf 8043618171440365453450) (lf 1035937877001551944) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575607) (lf 6272586620770541846548) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3424633)) (node (node (lf 123708011454621) (lf 125358956036148) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931077) (lf 855785095410728998) (lf 13758931077) (lf 13758931077)) (lf 860209) (lf 15301959732))) (node (node (node (lf 9887580933094851559428) (lf 1116987276057837596) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580123812) (lf 981890277923536960) (lf 846773498580123812) (lf 846773498580123812)) (lf 123709085556881) (lf 3211535)) (node (node (lf 10537312403) (lf 125357747929128) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 1053965472737525850) (lf 135802102669479) (lf 135802102669479)) (lf 15101321375) (lf 3522881)) (node (node (lf 103914386186389) (lf 128657491591258) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926222913568) (lf 5903651740395191353366) (lf 175926222913568) (lf 175926222913568)) (lf 15504007335) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 1053944579600367670) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 8560262124484747264048) (lf 5436416069) (lf 5436416069)) (lf 8121147495) (lf 102260353220619)))) (node (node (node (node (lf 1138821) (lf 1116998268757737483) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109426215) (lf 1053962171786674230) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 129206509478091) (lf 136904835801273)) (node (node (lf 1187979) (lf 1116978477548617756) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 1117002666804428872) (lf 11745452199) (lf 11745452199)) (lf 14497235092) (lf 3490077)) (node (node (lf 14563942551) (lf 136355146301480) (lf 14563942551) (lf 14563942551)) (node (lf 105016045559979) (lf 828743704692031500) (lf 105016045559979) (lf 105016045559979)) (lf 141302345441489) (lf 3342681)) (node (node (lf 6375596055) (lf 128655343173684) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 7453250302382673575962) (lf 1597507) (lf 1597507)) (lf 136355080093924) (lf 11543150603))) (node (node (node (lf 1409392645) (lf 15704612950) (lf 1409392645) (lf 1409392645)) (node (lf 7046766629) (lf 9150485882748046737466) (lf 7046766629) (lf 7046766629)) (lf 114362968260748) (lf 140753999085790)) (node (node (lf 270353) (lf 119858310889512) (lf 270353) (lf 270353)) (node (lf 97318457409680) (lf 15705145430) (lf 97318457409680) (lf 97318457409680)) (lf 1843417) (lf 3260715)) (node (node (lf 85232590831888008332066826) (lf 1116992774689718326) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 6272613637970259607564) (lf 864795044787617948) (lf 864795044787617948)) (lf 15772442819) (lf 3457383)) (node (node (lf 10625756950164884652048) (lf 13690912820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495683) (lf 7010555471708161441828) (lf 13490495683) (lf 13490495683)) (lf 131407411994831) (lf 15704883211))) (node (node (node (lf 145140367032336) (lf 136354743804024) (lf 145140367032336) (lf 145140367032336)) (node (lf 8633913991695816810634) (lf 9150593969139103825978) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 16040714443) (lf 3211529)) (node (node (lf 10134659219) (lf 128655074705448) (lf 10134659219) (lf 10134659219)) (node (lf 1387137825643986964) (lf 125358956036182) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 122610245001371) (lf 3440955)) (node (node (lf 18143888236557) (lf 123158993928288) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 7010483405318030360596) (lf 105015911309471) (lf 105015911309471)) (lf 13208400238713586335782) (lf 3539321)) (node (node (lf 1335331) (lf 125359358738484) (lf 1335331) (lf 1335331)) (node (lf 13893181635) (lf 972878685722574886) (lf 13893181635) (lf 13893181635)) (lf 974899) (lf 136348770959412))) (node (node (node (lf 112711552868493) (lf 128653329858588) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580074636) (lf 1053962172457762880) (lf 846773498580074636) (lf 846773498580074636)) (lf 941365585509941392) (lf 3326223)) (node (node (lf 1286293) (lf 13690912808) (lf 1286293) (lf 1286293)) (node (lf 100617327796375) (lf 1117018066544164954) (lf 100617327796375) (lf 100617327796375)) (lf 1843297) (lf 3342661)) (node (node (lf 103914654638221) (lf 15705342124) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 828753600967917590) (lf 106115691389105) (lf 106115691389105)) (lf 16577781927) (lf 1116978477548142603)) (node (node (lf 29139809902597) (lf 1053947878135300150) (lf 29139809902597) (lf 29139809902597)) (node (lf 5973352521) (lf 8560262135479863541828) (lf 5973352521) (lf 5973352521)) (lf 7986798647) (lf 1008908580441292858)))) (node (node (node (node (lf 1204363) (lf 1117002668079775816) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 1035953270835429430) (lf 127005875364007) (lf 127005875364007)) (lf 129207314800843) (lf 1153058409375531192)) (node (node (lf 1302667) (lf 9150566931048665137180) (lf 1302667) (lf 1302667)) (node (lf 16040452263) (lf 9150566955237920948296) (lf 16040452263) (lf 16040452263)) (lf 52232775720983) (lf 3244321)) (node (node (lf 14564139157) (lf 11543429172) (lf 14564139157) (lf 14564139157)) (node (lf 102816351084699) (lf 7674512144379207122956) (lf 102816351084699) (lf 102816351084699)) (lf 1013431976446263456) (lf 3490139)) (node (node (lf 12819112095) (lf 1008911876090232884) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 7453277323980437848090) (lf 14161584323) (lf 14161584323)) (lf 131407411962059) (lf 102266124582923))) (node (node (node (lf 10000375941) (lf 125358956036107) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 128656552181818) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 5436465227) (lf 135255903944894)) (node (node (lf 5436088337) (lf 105557411659816) (lf 5436088337) (lf 5436088337)) (node (lf 3691421747) (lf 128657491853402) (lf 3691421747) (lf 3691421747)) (lf 136904298930377) (lf 3309873)) (node (node (lf 102814874558611) (lf 125356809224250) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 828753600296828940) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 128108474425509) (lf 3408241)) (node (node (lf 123705863954589) (lf 126457528238132) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543875) (lf 1044936279626416164) (lf 15369543875) (lf 15369543875)) (lf 16040911055) (lf 102258474123275))) (node (node (node (lf 352267) (lf 136355146301451) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 1117021362931564602) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 3326217)) (node (node (lf 10403111059) (lf 981886979388424232) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 1035951066443415638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 122060489179290) (lf 3244351)) (node (node (lf 1279039888305635348) (lf 136353133461624) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819292335) (lf 7453250299084138692628) (lf 12819292335) (lf 12819292335)) (lf 135805726957799) (lf 3383707)) (node (node (lf 11208532131) (lf 126459138850868) (lf 11208532131) (lf 11208532131)) (node (lf 13826064578) (lf 8560262118987189125158) (lf 13826064578) (lf 13826064578)) (lf 2023651) (lf 100061329932299))) (node (node (node (lf 112711552966797) (lf 1053942378832248860) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228259887) (lf 1117018064799334464) (lf 4228259887) (lf 4228259887)) (lf 1728595) (lf 3227927)) (node (node (lf 47832446984211) (lf 15705145384) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076626847213796245654) (lf 1117018066946818144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332287299617) (lf 3195211)) (node (node (lf 846764701413228684) (lf 864791188308672564) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 141300197744801) (lf 7010483408616565243930) (lf 141300197744801) (lf 141300197744801)) (lf 7047274569) (lf 100059182333963)) (node (node (lf 94569074278532) (lf 1053952276181876790) (lf 94569074278532) (lf 94569074278532)) (lf 14027399365) (lf 16712130743) (lf 128655343837242))))) (node (node (node (node (node (lf 286725) (lf 981890277923356683) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 981884780365398070) (lf 125355869642884) (lf 125355869642884)) (lf 15638143177) (lf 1693419988264484952)) (node (node (lf 385041) (lf 1026926278626246684) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 125358017413192) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 3195163)) (node (node (lf 12282224791) (lf 125358956036136) (lf 12282224791) (lf 12282224791)) (node (lf 16711688377) (lf 5534689831825006821388) (lf 16711688377) (lf 16711688377)) (lf 1585320401054597152) (lf 3244369)) (node (node (lf 2214846487) (lf 125356539822132) (lf 2214846487) (lf 2214846487)) (node (lf 141300197695665) (lf 6272640667264605274138) (lf 141300197695665) (lf 141300197695665)) (lf 8121032745) (lf 13691346984))) (node (node (node (lf 1597603) (lf 15705145355) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 918839889582620730) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8634058124478159274122) (lf 17248936159)) (node (node (lf 1695919) (lf 9150620974244193681436) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 1035953272043389000) (lf 4362477615) (lf 4362477615)) (lf 66526963769431) (lf 3227943)) (node (node (lf 118759605059732) (lf 15704883252) (lf 118759605059732) (lf 118759605059732)) (node (lf 855786745484361882) (lf 5682272791614206427148) (lf 855786745484361882) (lf 855786745484361882)) (lf 15504023779) (lf 3408225)) (node (node (lf 12819095703) (lf 112163608395828) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 6494001601647080685604) (lf 14161633475) (lf 14161633475)) (lf 130857655943338) (lf 11543429131))) (node (node (node (lf 13221798021) (lf 1035951066443415563) (lf 13221798021) (lf 13221798021)) (node (lf 129204227498147) (lf 128655343403066) (lf 129204227498147) (lf 129204227498147)) (lf 7449862223) (lf 17248821441)) (node (node (lf 14027071633) (lf 123151745187880) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 126459139686502) (lf 12282388627) (lf 12282388627)) (lf 52232909840411) (lf 3522869)) (node (node (lf 6862900449933387776138) (lf 109962706206792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405471) (lf 5682272796012252938260) (lf 106115691405471) (lf 106115691405471)) (lf 1044961022799544484) (lf 3252619)) (node (node (lf 15100813469) (lf 126450683002932) (lf 15100813469) (lf 15100813469)) (node (lf 13490495621) (lf 7969786164642314584102) (lf 13490495621) (lf 13490495621)) (lf 7449944113) (lf 119856096297012))) (node (node (node (lf 1663115) (lf 125354794876956) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 125358017347648) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573321) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 112163608395816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 136355146301526) (lf 105015777091751) (lf 105015777091751)) (lf 12913153249393756454942) (lf 3440961)) (node (node (lf 88521223397517) (lf 1008926174841929818) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028272) (lf 7969930269934786052116) (lf 175926223028272) (lf 175926223028272)) (lf 15638257831) (lf 837755301926486044)) (node (node (lf 12013854883) (lf 8043618185729653817398) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1044936280431722544) (lf 1646665) (lf 1646665)) (lf 1728691) (lf 128655075401782)))) (node (node (node (node (lf 286739) (lf 1035933474257109003) (lf 286739) (lf 286739)) (node (lf 10846928735012546469922) (lf 128655074967606) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1486230763019452426) (lf 141303956300009)) (node (node (lf 647199) (lf 125358017052700) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 125357748043848) (lf 11879702695) (lf 11879702695)) (lf 14161584277) (lf 3375389)) (node (node (lf 12416376981) (lf 126459138850856) (lf 12416376981) (lf 12416376981)) (node (lf 1414164371814629418) (lf 6124985642184786214924) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 141302345490641) (lf 3490135)) (node (node (lf 4228112411) (lf 112162668757044) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595545760) (lf 6494019610548032061466) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 128108608659657) (lf 15301959720))) (node (node (node (lf 172037) (lf 15301525515) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 8043681238323460374586) (lf 57727649128487) (lf 57727649128487)) (lf 114912724033677) (lf 16577847487)) (node (node (lf 2214731789) (lf 102266124582952) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 123158993305686) (lf 106114751766673) (lf 106114751766673)) (lf 1549304248956297288) (lf 3162411)) (node (node (lf 50031738724379) (lf 981884785868357686) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 7010456379322219577356) (lf 12953559213) (lf 12953559213)) (lf 15772475619) (lf 3539297)) (node (node (lf 1318945) (lf 125357747929140) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 8781397866791225835556) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 7449927759) (lf 123156846174304))) (node (node (node (lf 145140366835716) (lf 15705341963) (lf 145140366835716) (lf 145140366835716)) (node (lf 129205167022243) (lf 1026943872825819194) (lf 129205167022243) (lf 129205167022243)) (lf 16040730831) (lf 3547567)) (node (node (lf 1543675923) (lf 981884780365135912) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 1117019165116268646) (lf 29140480991253) (lf 29140480991253)) (lf 1558295504352788506) (lf 3522871)) (node (node (lf 8043618172539877081226) (lf 128656283631688) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 7010456383720266088468) (lf 12953575599) (lf 12953575599)) (lf 61029942616103) (lf 3449251)) (node (node (lf 15100813457) (lf 1035947767908483124) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 882806693175001126) (lf 125907840311429) (lf 125907840311429)) (lf 663601) (lf 126450682724363))) (node (node (node (lf 1206973497100812292) (lf 112160655441948) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 792728653582860428) (lf 125357211172928) (lf 792728653582860428) (lf 792728653582860428)) (lf 123709085524113) (lf 3244303)) (node (node (lf 1220755) (lf 1035937872303685672) (lf 1220755) (lf 1220755)) (node (lf 135802102669463) (lf 9150593986731289870426) (lf 135802102669463) (lf 135802102669463)) (lf 14967070927) (lf 3547567)) (node (node (lf 103914386186381) (lf 1117012565899018330) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691421881) (lf 6051225692985136201750) (lf 106115691421881) (lf 106115691421881)) (lf 16577847527) (lf 1008892084880637963)) (node (node (lf 8338730055520019054755) (lf 7379562420672666271798) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745221) (lf 8781695110963702595632) (lf 57730333745221) (lf 57730333745221)) (lf 8121147479) (lf 102263910219834)))) (node (node (node (node (lf 1204357) (lf 981894679258415176) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109418018) (lf 9150566945342316298294) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 120410282221763) (lf 1153058410315186392)) (node (node (lf 1302673) (lf 1026940572277620764) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 8265123239698251857992) (lf 12819226795) (lf 12819226795)) (lf 118761350267028) (lf 3522845)) (node (node (lf 14564139159) (lf 100067101294644) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276715) (lf 7010429357724455305228) (lf 105015911276715) (lf 105015911276715)) (lf 123709622460577) (lf 3359067)) (node (node (lf 6375858207) (lf 1116994970222805044) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 7674611231267590848538) (lf 5033730115) (lf 5033730115)) (lf 128108541542600) (lf 11543863348))) (node (node (node (lf 4630618117) (lf 136347495612427) (lf 4630618117) (lf 4630618117)) (node (lf 7046832169) (lf 981896881435787322) (lf 7046832169) (lf 7046832169)) (lf 112713499443340) (lf 140753999085758)) (node (node (lf 401425) (lf 123156845821992) (lf 401425) (lf 401425)) (node (lf 105564995960976) (lf 136353133035606) (lf 105564995960976) (lf 105564995960976)) (lf 16711885001) (lf 3309867)) (node (node (lf 85232590957989897410068490) (lf 112162669690938) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 7010483400919983849484) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 3506535)) (node (node (lf 87046201075363972919820304) (lf 119860458373172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907571876035) (lf 7231916400593078714404) (lf 125907571876035) (lf 125907571876035)) (lf 131407411994799) (lf 136350985551883))) (node (node (node (lf 1138699) (lf 128658296324107) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1035953271103864890) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1827023) (lf 3227913)) (node (node (lf 10403094675) (lf 864793387331960872) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1035947767908483158) (lf 169328347742228) (lf 169328347742228)) (lf 120410684874907) (lf 3506491)) (node (node (lf 15944730714125) (lf 15302492332) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325111) (lf 7969714097152671875092) (lf 12819325111) (lf 12819325111)) (lf 13208400242012188368934) (lf 3187075)) (node (node (lf 2617548835) (lf 1035951066443415604) (lf 2617548835) (lf 2617548835)) (node (lf 15503794371) (lf 999900283486847014) (lf 15503794371) (lf 15503794371)) (lf 811059) (lf 837769590141796363))) (node (node (node (lf 95118293049477) (lf 1116978477548339228) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 9150566950839874437184) (lf 1433647) (lf 1433647)) (lf 1008921229322190992) (lf 3227925)) (node (node (lf 1220741) (lf 119860458373160) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 1053968771272458330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 53332690018385) (lf 3424585)) (node (node (lf 103914386137229) (lf 136354744074360) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691389089) (lf 8560081966206000955414) (lf 106115691389089) (lf 106115691389089)) (lf 9076870068535266394278) (lf 1116978478823964700)) (node (node (lf 1315073083908046852) (lf 918844287360761910) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7047094345) (lf 8560262142076933308496) (lf 7047094345) (lf 7047094345)) (lf 7986667575) (lf 125356808290315)))) (node (node (node (node (lf 1335435) (lf 119860458774618) (lf 1335435) (lf 1335435)) (node (lf 100067236438178) (lf 128658162761782) (lf 100067236438178) (lf 100067236438178)) (lf 129207314768067) (lf 2105533)) (node (node (lf 1433739) (lf 9150593952646429409308) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 1026943873765343304) (lf 16040583343) (lf 16040583343)) (lf 12618104422856315822162) (lf 3277089)) (node (node (lf 14564139169) (lf 119858310889524) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844221098) (lf 7969660049559096819724) (lf 855787295844221098) (lf 855787295844221098)) (lf 1153045214564909216) (lf 3539291)) (node (node (lf 14966595743) (lf 125357210992692) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 8560081968405024210970) (lf 15235326147) (lf 15235326147)) (lf 131407411962027) (lf 102266125246522))) (node (node (node (lf 11074117765) (lf 125358956437594) (lf 11074117765) (lf 11074117765)) (node (lf 1342097980609806346) (lf 1117004870257147962) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 6376005711) (lf 2105593)) (node (node (lf 10805715085) (lf 109955995041832) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 1117012568046501978) (lf 3959857203) (lf 3959857203)) (lf 15101272265) (lf 3375413)) (node (node (lf 120407060603027) (lf 112163072344128) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 828755799320117260) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 125909316706469) (lf 3441009)) (node (node (lf 12953329823) (lf 15705145396) (lf 12953329823) (lf 12953329823)) (node (lf 13758963909) (lf 8781695104366632828964) (lf 13758963909) (lf 13758963909)) (lf 16040911023) (lf 102263909990452))) (node (node (node (lf 614411) (lf 136355146457208) (lf 614411) (lf 614411)) (node (lf 103915460059301) (lf 900825484362317888) (lf 103915460059301) (lf 103915460059301)) (lf 6510223433) (lf 3178765)) (node (node (lf 12013723795) (lf 1008908577555300392) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 128657893621846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 120410617757850) (lf 3309887)) (node (node (lf 1279039888305635340) (lf 15302230102) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292319) (lf 7674638249566820237332) (lf 12819292319) (lf 12819292319)) (lf 16040927463) (lf 94568469200907)) (node (node (lf 11476967587) (lf 15705342004) (lf 11476967587) (lf 11476967587)) (node (lf 126457663258818) (lf 8781695105466144456742) (lf 126457663258818) (lf 126457663258818)) (lf 2023635) (lf 981884780365135883))) (node (node (node (lf 6346382602072256233604) (lf 918836589034422300) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 1117021363334217792) (lf 7449485359) (lf 7449485359)) (lf 6107619411) (lf 3277079)) (node (node (lf 1252030385236402194) (lf 136353133035560) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 9076653869361651826838) (lf 1117021365481701472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1585320401457315920) (lf 3244363)) (node (node (lf 846763051944411276) (lf 112162400288820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 7453205266386399789082) (lf 106115557171377) (lf 106115557171377)) (lf 7047274537) (lf 102258474024971)) (node (node (lf 125355869642914) (lf 981896881167351862) (lf 125355869642914) (lf 125355869642914)) (lf 14564270277) (lf 2023655) (lf 1116994970222805003))))) (node (node (node (node (node (lf 548869) (lf 1008911876090232843) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1008906378532274230) (lf 1368103) (lf 1368103)) (lf 128107668971721) (lf 206716307161192)) (node (node (lf 647185) (lf 8265042150715703230492) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 1035940077903855688) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 3244315)) (node (node (lf 100615985488019) (lf 1035947767908483112) (lf 100615985488019) (lf 100615985488019)) (node (lf 136352328261814) (lf 5682263784414951669772) (lf 136352328261814) (lf 136352328261814)) (lf 123710025179345) (lf 3260753)) (node (node (lf 4228128799) (lf 128655074705460) (lf 4228128799) (lf 4228128799)) (node (lf 141300197630113) (lf 6494001596149522546714) (lf 141300197630113) (lf 141300197630113)) (lf 7047028777) (lf 5771689995))) (node (node (node (lf 873787397950750852) (lf 15705145483) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26940786663461) (lf 8043645209526441345082) (lf 26940786663461) (lf 26940786663461)) (lf 114912724082885) (lf 17248936127)) (node (node (lf 927837191354318986) (lf 1117021360918298652) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4362477609) (lf 128658162909256) (lf 4362477609) (lf 4362477609)) (lf 66526426882121) (lf 3260711)) (node (node (lf 118759605141654) (lf 136350985551924) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953559227) (lf 5903633720499123699724) (lf 12953559227) (lf 12953559227)) (lf 15772459235) (lf 3440993)) (node (node (lf 14966579351) (lf 109956934729780) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 828753601907441700) (lf 15235375299) (lf 15235375299)) (lf 129207784521898) (lf 119858310889483))) (node (node (node (lf 882795696851353733) (lf 128657893621771) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 129205167038635) (lf 1026940574290886714) (lf 129205167038635) (lf 129205167038635)) (lf 14027448523) (lf 3318163)) (node (node (lf 14027202705) (lf 15301247016) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 15705342156) (lf 12550824099) (lf 12550824099)) (lf 1558297154224275530) (lf 3359031)) (node (node (lf 8043492070650799079562) (lf 981894681473007688) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575611) (lf 5903633724897170210836) (lf 12953575611) (lf 12953575611)) (lf 125909249589412) (lf 3375481)) (node (node (lf 106113677893777) (lf 15704178740) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 8560081975002093977638) (lf 125907571875973) (lf 125907571875973)) (lf 7449747505) (lf 123154631229492))) (node (node (node (lf 1155085) (lf 112161730035740) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 128656552230976) (lf 103915728511117) (lf 103915728511117)) (lf 123709085556937) (lf 3326221)) (node (node (lf 1220629) (lf 109956934729768) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 1026943874973302874) (lf 105015777091735) (lf 105015777091735)) (lf 15101321435) (lf 3473729)) (node (node (lf 103914654638235) (lf 125358956707930) (lf 103914654638235) (lf 103914654638235)) (node (lf 175926223028256) (lf 8560226080294565445652) (lf 175926223028256) (lf 175926223028256)) (lf 16040911075) (lf 864776894657298443)) (node (node (lf 15235080355) (lf 8264979114614571089974) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852101) (lf 8560145030894435418160) (lf 48933703852101) (lf 48933703852101)) (lf 135255098540210) (lf 864793387331960843)))) (node (node (node (node (lf 548883) (lf 128655745875979) (lf 548883) (lf 548883)) (node (lf 10847144907794660253730) (lf 8265123229802647207990) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1486237360290619402) (lf 136905775456441)) (node (node (lf 647215) (lf 128656551936028) (lf 647215) (lf 647215)) (node (lf 12819243183) (lf 1035937872303800392) (lf 12819243183) (lf 12819243183)) (lf 14564237461) (lf 3391773)) (node (node (lf 14563860629) (lf 15705341992) (lf 14563860629) (lf 14563860629)) (node (lf 1414164371814629402) (lf 6272559594774731063308) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 123710025113761) (lf 3178841)) (node (node (lf 6375596059) (lf 1008908577555300404) (lf 6375596059) (lf 6375596059)) (node (lf 9445602264933595480224) (lf 828755800259641370) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136904835915977) (lf 126453166161960))) (node (node (node (lf 303109) (lf 126450683002891) (lf 303109) (lf 303109)) (node (lf 7046766631) (lf 8265042167208377647162) (lf 7046766631) (lf 7046766631)) (lf 114362968260804) (lf 16577716415)) (node (node (lf 3288473613) (lf 109962706092072) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 15302492246) (lf 864788446912544912) (lf 864788446912544912)) (lf 15101272265) (lf 3195179)) (node (node (lf 50031738740763) (lf 125356540788790) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 7453178237092054122508) (lf 12953559197) (lf 12953559197)) (lf 15504007363) (lf 3359079)) (node (node (lf 53330676293661) (lf 128656282812468) (lf 53330676293661) (lf 53330676293661)) (node (lf 1459205866317692932) (lf 7453250307880231714852) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1648378493358686254) (lf 15302230027))) (node (node (node (lf 1188989886728896516) (lf 15705342091) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 6862972516324592599178) (lf 8486511182484352008250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1695947) (lf 3383707)) (node (node (lf 1812111379) (lf 1008906378532012072) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 136355146989688) (lf 169328347856932) (lf 169328347856932)) (lf 122610245066955) (lf 3359035)) (node (node (lf 1286173) (lf 1117002670294368328) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 7969687075554907602964) (lf 12953575583) (lf 12953575583)) (lf 13208400242012188368994) (lf 3473785)) (node (node (lf 15101075617) (lf 128657490919476) (lf 15101075617) (lf 15101075617)) (node (lf 15369543813) (lf 909828290939273254) (lf 15369543813) (lf 15369543813)) (lf 7047094321) (lf 15704612916))) (node (node (node (lf 95118293082253) (lf 981870486713958428) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580123788) (lf 8265123235300205346880) (lf 846773498580123788) (lf 846773498580123788)) (lf 1008921229322191048) (lf 3260687)) (node (node (lf 10537312403) (lf 128656282812456) (lf 10537312403) (lf 10537312403)) (node (lf 105015642841255) (lf 1035953273251348570) (lf 105015642841255) (lf 105015642841255)) (lf 14967070879) (lf 3195205)) (node (node (lf 88521223348365) (lf 125359359361120) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691421873) (lf 6272586621870053474326) (lf 106115691421873) (lf 106115691421873)) (lf 135805726941351) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 8043645207327418089526) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 7969930296323065118788) (lf 5973286981) (lf 5973286981)) (lf 8121147447) (lf 981886979388424203)))) (node (node (node (node (lf 1335429) (lf 125357748478024) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 1026943872557383734) (lf 100617059360931) (lf 100617059360931)) (lf 129206375243971) (lf 1153058410315186360)) (node (node (lf 1433745) (lf 8486484144393913319452) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 1026940575230410824) (lf 16040452267) (lf 16040452267)) (lf 14094467220) (lf 3178785)) (node (node (lf 12416458901) (lf 109962706092084) (lf 12416458901) (lf 12416458901)) (node (lf 105015911276699) (lf 7231790286609372577804) (lf 105015911276699) (lf 105015911276699)) (lf 141302345375905) (lf 3391835)) (node (node (lf 10805829787) (lf 900825483422728244) (lf 10805829787) (lf 10805829787)) (node (lf 1614019) (lf 8191120065332397817882) (lf 1614019) (lf 1614019)) (lf 136355080093896) (lf 100067101294603))) (node (node (node (lf 4630683653) (lf 1008926169741606923) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 1008918479200059450) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 114362968211596) (lf 140753998954686)) (node (node (lf 663569) (lf 15302230056) (lf 663569) (lf 663569)) (node (lf 105564995944592) (lf 1008926176989413466) (lf 105564995944592) (lf 105564995944592)) (lf 1777865) (lf 3244337)) (node (node (lf 102815008792731) (lf 981886984891613242) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 7969714092754625363980) (lf 35738356244535) (lf 35738356244535)) (lf 8634112179769926238370) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 123158993305652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13758931139) (lf 7969786163542802956324) (lf 13758931139) (lf 13758931139)) (lf 16040943823) (lf 136350985707640))) (node (node (node (lf 106507) (lf 1117019159478976523) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 128658162794554) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1958095) (lf 3260681)) (node (node (lf 12013707411) (lf 112162668757032) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 128657490919510) (lf 1499191) (lf 1499191)) (lf 122060489244874) (lf 3522875)) (node (node (lf 18143888187405) (lf 126457528811622) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325103) (lf 6493992585651732906004) (lf 12819325103) (lf 12819325103)) (lf 131407277777123) (lf 3219847)) (node (node (lf 2885984291) (lf 128657893621812) (lf 2885984291) (lf 2885984291)) (node (lf 15503843529) (lf 1044936279760633894) (lf 15503843529) (lf 15503843529)) (lf 679987) (lf 837769595577647158))) (node (node (node (lf 112710479093893) (lf 8043600157037493141532) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719403) (lf 1026943873228472384) (lf 3288719403) (lf 3288719403)) (lf 1008921229322158224) (lf 3162391)) (node (node (lf 10537312389) (lf 123158993305640) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 1117021365079048282) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690018337) (lf 3457353)) (node (node (lf 720662262378037388) (lf 1117019162968784998) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115691323553) (lf 6125039693076896153626) (lf 106115691323553) (lf 106115691323553)) (lf 1908841) (lf 11543052299)) (node (node (lf 125905692565667) (lf 900819986804178998) (lf 125905692565667) (lf 125905692565667)) (lf 7047159881) (lf 2040055) (lf 1035930175722176523)))) (node (node (node (node (lf 1597579) (lf 15302492171) (lf 1597579) (lf 1597579)) (node (lf 126455515504802) (lf 1117018064128245814) (lf 126455515504802) (lf 126455515504802)) (lf 8043708269824413548682) (lf 2097340)) (node (node (lf 1695883) (lf 1035953269090598940) (lf 1695883) (lf 1695883)) (node (lf 8781505959783715651750) (lf 8486511190180933402696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12618104419557713788950) (lf 3195173)) (node (node (lf 101165808402580) (lf 123156845822004) (lf 101165808402580) (lf 101165808402580)) (node (lf 855787295844221082) (lf 8191020978444014092300) (lf 855787295844221082) (lf 855787295844221082)) (lf 1153045214564843680) (lf 3162463)) (node (node (lf 10671579287) (lf 1035933474257109044) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 7453340374375221149722) (lf 1663171) (lf 1663171)) (lf 131407411765419) (lf 105564659515403))) (node (node (node (lf 13221601413) (lf 1035947767908483083) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 981886979388653626) (lf 102816082665643) (lf 102816082665643)) (lf 7449747535) (lf 2105569)) (node (node (lf 11879456909) (lf 13690634280) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 125359359623264) (lf 3959873587) (lf 3959873587)) (lf 16711950553) (lf 3391797)) (node (node (lf 120409073885339) (lf 981890283426496576) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732417495893667069982) (lf 7453250294686092181516) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 128108474179749) (lf 3457393)) (node (node (lf 15100813471) (lf 136353133035572) (lf 15100813471) (lf 15100813471)) (node (lf 125907840344261) (lf 828755801064947750) (lf 125907840344261) (lf 125907840344261)) (lf 1076488969238724782) (lf 105557411659787))) (node (node (node (lf 1155211) (lf 837755296490520604) (lf 1155211) (lf 1155211)) (node (lf 95119232770189) (lf 1026930679088742464) (lf 95119232770189) (lf 95119232770189)) (lf 12396644407632502259728) (lf 3195149)) (node (node (lf 14161207443) (lf 125356808290344) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 126459138850902) (lf 105015777091763) (lf 105015777091763)) (lf 1826911) (lf 3350935)) (node (node (lf 1279038238836817932) (lf 126455380754518) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 8560081965106489327636) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 131407277777063) (lf 94568470110236)) (node (node (lf 12013838499) (lf 136354743648308) (lf 12013838499) (lf 12013838499)) (node (lf 15436677314) (lf 8560081977201117233194) (lf 15436677314) (lf 15436677314)) (lf 2023603) (lf 125356539822091))) (node (node (node (lf 7526974222789667537028) (lf 8043618171436002656284) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 112163608510536) (lf 3154468903) (lf 3154468903)) (lf 1794259) (lf 3293463)) (node (node (lf 1252047977422446610) (lf 119852807929896) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 9076653868811560468630) (lf 1117019166726881382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1585320401457315872) (lf 3342667)) (node (node (lf 846764701413179532) (lf 100061329932340) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115557171361) (lf 7969714100451206758426) (lf 106115557171361) (lf 106115557171361)) (lf 66527500755017) (lf 102263909990440)) (node (node (lf 1026915284114751620) (lf 125358017265718) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 15638012101) (lf 2023607) (lf 900825483422728203))))))
set_option maxRecDepth 524288 in
private def p25490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cca37bc7410ded17663ad85d88e271d6c39746df8dbe1c4a384c6df0e111bce36f86f28e431c8439c47118e6e1c4234ec7370d391bbe3ab86ee8d3f1d5c34f45d98e861762651c0d1194504c60c181309a3f112468f4c7d8bf231f2627c063189d312e0318c4a989b018c6264c3d80c630f260bc0c5182d107e032841e8103017c040442180ca108212bc06304ad093e031824e84a3018c128425380c6094a602c06318090956031825480ff017c03f407d80be01f2600c0611801051e0308146828b01840a2414b80c2052a611c39f184533ae31f861e8263016406781510261307629980268d5f09ec05c8363055119ee3228c2c8cd7063416c8cea89c7143c60e40918d621abc3a287570cf619ac07f84e3012134d619483208dbb32cc1c8c7210db90e261c8861d07111bfe36f86fe8d071d543414d33819a03f2698c2711a5f02fc15a4d2d80c2068c6934c0780c6301a337c66f012134ae25e85209a53031c22480a69a4f031c692c44b014d32e665c806c9a470a4415a466d812219b43a2867b1a1203f2690c3630361347e201856507c132a66548090991b09fc64646fb8eae1bea68ec0630516029a211c065084519a604886690eaa19440278005191d32ae0488cab01fd109603284249a370a340534d1987d6117a68bc099014a0aca68ac2d90d51344e015806c9a23026415a4d0f812219b432a804e9a1b145423b46738ce60242685c09501420aca684c2d70439341e32a87049a0b0ee42a34d038cd20242647cc8f041d3406200847699ff08a4017804a8d6f195435b4cfd816608ac13c86a899f700c41f8804c992f060404a80a1067e0d8415a46a999661c84354820d001a001464b4cb38cb219fc6594ca99952084a64dc091193606da35ac7210d691bc63a286f099f307741374cb99972024267bc03d04be33d60ee81fa99e719ac0484cf199b60daa677c0bf055d324e0ed8c9280d302ac034804d19db19543304ceb81a203f211dc30b047533a623e84e1099133860508ce099cf016c11d4ce5846e1aac3a746d18eb21b42671c0b3030a06c407e8cad0d35338604a82b499b302fc66c4cdf889232fe1cb83da8ccb1ad4390866484cb017c05f8265197d33760e7852099b71d2c3724cd984ca0aca66bc28d043933561e485468d571d043554cd3851a1cfa668c47909fd1c5e3ac8716999f162c2a14c6b854e0d92367cc6b0d9d1d2e3a6874a8ce319c40484ccd857a0b42665c3650c9f193c3674cc9857a0b3a0b7c0bd02dd331e22680a69913025404d8c8899870af46614c9f847a024464f86ae8d5b1d5435646a58e8a1a92662c69b0cab1d1432a4cc3859e318c1874cc18eb61b3a32fc7570cbd32fe01e807c997b016c0ec8cb5047a1a8c65dc7570d5d32a665486a4997319a43aa865c996f19b40484cb583b2083a659c04b000603f2658c065195f111c05346bb8d760242656c7450cf532ae33d8ca98e8a19b235dc66f185603f2323c6470d7505be02f816f191119de3aa867683e707cc4904ca7805e02cc652c04b19170244645865099270a64172821c8d131cdc34446a199261a82651c18b01f932863aa86a08d0b1d5c3424c9f8eae19aa64ec6970365326e6458696829301840a44c99812a0aba33ec67d0e6e1a9a64bc0fd0096325633b8c938eaa1942102c063040930860328c209923191c3544c8f8d5202443238670840b0a5412941fd83fa005c102414d80c20532646c1d90419053606d814c99171d543344c89807601f2643c2990e7f076c10e464b8c961cfa642c39707bd320e00c802503f53206030814c8d9b12a422e85831885193632686cc98c7318c3674c7f83ca079c2f34c7d896a31ee2c7861498f304b40ad4c5798ae1b3a63bc7490d7f1d6435f4c7588fe31ce1de84908c931d2c32486e506c931c6150836498df17c424e4c6d88fe124a370c1e1004d193e32786e098d7193c370836698d31b84363c75b0d8d319e0d7836698cb070407981788d831b041b386490dc9318e3ad86bc98c30aec10582da8aa7082c16d85d50aa51c5638a875b0d19317e2fb863498bb1c6c39586d498b71d6c38a4c598e2a315e3ad87468e171d6c3854c55863e0c8416382508a6f14dc2f34c538d2231463a686c08a6f00840118536989f07ac14b8250989b0a541274c4b85260942624c3c9085d311e25886430c29311620c842e9887181427e84798e961d34393446f88de026423c4c418c7a185a0efc1df03ba0c8a61fc31f0646018c0ee829504a130f60ee825d049d30ee22a8c1a98730d1c18f4c13873e304a61bc065089e0e7c2124ac5959215e4562461b8c86186a61ac329064530ce04a809909e130c622a81a709e11b663aa86d8985f1904616c32d0c3d30ae39b867c98530f74613c5590ac2179a612c09f004d07860ef81e10bcd308e22783da984311442124c1f88b2029a60ec44b18370674278471f8eaa1c7a60cc5f70c31305e287844b08ed30561c182b498270194227841e8a2f145c30f450d8a1a187a606c06507323032608c44907f6303e1cb83dc981b109c223841e98170cc430f4c09865e187a603c29704a530160f1824e844b15c4112446588ca11b40534c038c860c0c25f86189803038c0a34bff8bde18225fec4810906009a5fdc2bf066e0c32112c1e3052608925fcc4e108fa131a5fbc45d1585) (q (ReplayFast.packedGroup 6 0x38ae67d8e29992a03f2713c28d1c45020601f80809c4b07a40f585e69c47076c10f4e2190ae0cc403f4d87872e361a70fc05d08821be270ec23517ad386e1428195196d38660d083190289385e0618e158336029a709c0c31c2306740534e0f88ae0f82706c28b0565382e22484729c130a2c12c8e0783ba093a702cdfd014e01841914e03818a02f458d4e01898a1042331c6890cc601aa6ffc03701d137f60318295014d37ee2d18c369bf303340688b069bef03846404df5808a009a6f9c63f0c6537c630085e69bdf09dc0eb823c9bdb067c06d8108988b113c6224deb83420c6414a835e856f0c6462642b1856e025c1584de998a21b926f3c34305820c726f2c07b02fd378e4ef8585118d378606a81449bbf0ef424c4ddd8bc215026edc47f0921373e14b8c3c9b8b030423a4dbf860a1862622c39f07b9215e060808090ab11fc24b484b80f604fc0be484588fe20fe1e48496905f0f0c24c48238da631446664819848e30d2406c5270b411fde20c84d68fc71c9427e47cd827e13623d8c52b004d1dbe3a886088e371bbc38146239046212c6df8641101a18fc42286230daa1a4c6dc876f00aa016402e80570f62215403d871b107e10646b18435165e09141dc83cd027a009a38dc84b0c461b5438d86d318a2016402e8ddb099a175c3e646238c46212a3e6c3c9092e039c16887cc8c4b14ac29480268c4736fc31f88450c4a1d44394863d10ae1f8c311883f105e17b425284df0d9a13f440c845b10460efc62288548c4b36fc31e8857105e17b431f8845094a1822311cdbf0fc6188c312805900b6376c3d8884b10aa149c2f385a30572091c6e247e39b9e20fc6df863d10ae18fc42287f70e921f8c252882e8fef36fc31f884500b21c5c674882e8fc7373c41f8ddb1b7e18f442b861d17fe1f8c2ff8ddd0bce377c3fb83550c760c742ce88549bbf016402d83110ba618226eec05900b60ae41608dc49bb736fc31f88450c7a215c320880d00b2017423d84cd0e3a1c5c34a87251b721dbc41187b1109601ec1e4882f086e1384252845b09f9376623f84d69baf11fc26c4dc78bba135a6dfcdc70e3a1b5c3d8861f00b2016c1948dbe9bab18246e9ccdb06cd06ee0e481bb014d374607984929b9b0ca430f4dc79b9a20fc6e3884509ce373e23f84d71046106442a4dcd80b20174266847d105d372e19a83669b8f372c3fb8dc70ede016402d87b1185e1f3440682bd1b720c44660868c9b97187c19487b09b93091c2d14dc78c3e0cc43d84dc586221fda6e1c3270c3d3706123831c9b7f1fdc3e68dbd857a0c426ddc1dd04a136e602c80571b6f06bc0ae4db599d21c643a586089b67017c05e80a69b6300540fd4daf872e0ff41ed4dad807e01fa6d5c423084a0e6421b4d25833a0314692433b84f60d8c19d4da9806202d411a83f1009d369e29685a09b3709ec1b1867107220cea057c0af1b35369605780350ea9368e0cf80db028936862688c008a3712f428d4d9f83220b6407e4d9d81aa065c0b181449b3700d40364d99828a052407184d68eb709fc0ec830b05b21d6a3acc4070eb1365e06382b2983b14d460e4d95898613c26c9c02301ae03641f185678ace15b42f34d9188fe13726c7c5ff0c650e8e1d183a10bcd19f6350820e8a2f0b64335867d04190e1e14783731b110e0628b83870702187a28bc1730a2e0ad415b80a500f611d21bcc44907b90dbe1b783790c3d363620083da8eb71d6c6734d8b83aa33fc350820c9b13031c15a437781860dda6c3c3ff07b9361621e86f89b0706940534d8186fa187a6bfc02b07d60134676806a9afb31a41b24d7b8b6e18ca6bcc5270a8135de14882b29aeb130c09a437786ee0ad26b9c1a906bd0bf613382fc9ae30dcc14782b49adf0a3c0d48d26983f06a460f4d6d8a5a169a6b5c0d3021135a60d9806b0cbe1a626b3c45507c5307e14e8c1e9acb11541f04d638a4e169a6b0cd0708bd357e1cb8d5d88aa0f6a332c02b015619926adc2d706bd3566015804a9aaf11241ed4d55859e1afc37183649aa70ffc1ed4d518aba0f8a6a7c1e1040111c6224847085fb02f417e4d4d84d2187a6a5c02507a135261f980529a8f1bbc1d64c9d8df232721cec39d036535160d484f09a7734ec1af4d43872e0f8a6a0c1d919421ab41068ce705ae0c241af4d3f8a960f8a69ec1e10405303e22b8c0e8eb71d6c3584d3b853a18ca69cc44907c534de052835e9a67115c053439d873a1a6a653c0331a0519860358ca70cc1346632a80529a27030421680808ccb01ac332823c9a0701ac330839d8cea03a21cdc39d0736179a67ec18f0df132f60258c951945306631e8c1899731b1c35e4ca78caa012a3adc6a519191d66309859685fb145c23b42f585ea177c17e47578caa1b6a048c19301211d5602b8cb88e9b0614653423b80b608ea3a2c0b71a3101a602b80688e8706146994741830a03fa39cc18519f91cde02b8d128e6709fc65e4731808207ea036c05700d908f602d823c82670164099413580b204d2206c05d0819103e02e840e80d7015c035441180ba1042395c74d0e611bd63a686f48d971d34365468f8eb21a3a33ac7450ce91be63aa8d028ddb1d5437c46eb8dda1baa36bc6ed0dad1b1637686c48d2b1bb434a47298e561ca238dc72b0e351c36395870c8d271cac349472f8e82) (ReplayFast.packedGroup 6 0x39de73b8bfe9e0b374c5ff4f03879a3c060fc85469dff065c0534efd85160ad277dcc5305a9056e0d7815a9df3078c149825696ff18e431b85fd16fd3bde2fb86369deb065c0e84ef3834e0422778c0b30365145e14285169b27115c6c94d6d831e35b2777c0b100d5382e0638e0a9c2f0a3c70b484b8656212a6bfc0b11afd08ee140823a9ddb00ac0344ed383ca3b4a0ffc04503fd3ad621d8eb49db3068c7514ead817e3ab2747c0331d1d38860608e2098730c9c61c4e638c823b626e7c1a31b9d30f614a8c3c9b4318f47314c4f834636822cec59d189d317e31e8c5e980b0a4c60244238846108423f8399092d3bae09f84da9dd313642f283229dcf016402d8dbc9dcb116414b80a69dc711546d74ee18bbe0c7276fc4af0a31185e2c586170c2a15d414c82e508aa36bc39f85449dbb0b0417b4edb868e18d276cc34b1bcd3b5e14682229dab008400a82009da70b841104ed183b60882767c41f1ac53b3629385429d97179417d4ec9992a0132763cd6b02512dfe22982970b3e16fa5b6c1d916d92cde31f863696632cc459b8b7e8af715ec2c18afe9d8b15e42c288ec9d870c8c12c8c3e9d833b04554858511d53b062c3858312213afe554857915490fa601583e89b9f038c6e74ebd83aa0a1410641ff84b214fc0ee81fe9d77068c6f04755816210fc3aa4eb98bce0e6c75bc531004d3ad61ca841098971574721466183c6312a1f4c0ab0cc100e601c83e90759363e6c7835e9d6714cc20b85a09d63091c1354eaf83860cbc320838c9d5b096c01f807c8e370eac38d845e9d571bb42064ea98ca2012a753c4d908493a96324860a9d47134c0a34ea19d0e11da61ec31318793a7e16b8dea9663055c0a88b309d3b31b42784e9b8e52141274cc63f0a413a5e1b585050e521ba274ac42708e53a4e6368c0c9d230644738417382e6187a3b7c4b30a4112762f6849d0e1a1dba6b4c0b31ad13a3e0ab80ad00d53a3633a86869a0700cc0568d029d171504744c5e1092d3a1e289861e9d0b0b6439c4e838a4a1502740c02b0ea939fe19581469cfb17b43044e7b8c0e31dc1684e7983b2323a65ac27f1969362e1148d8a86fb0df46c447bd8f7a333273bc7490d7e2e0273ac5250a8539ce2cc85970a4a151a738c2851a2939be35f82d49a07055c6814e6d8cee03f2735c4190b4139a603d84369ccf1d2435f82ce86db0db43054c418bee3102732c0311cb60132731c5f70c2939861828c189cbf17ec181863d0c31355615d8d549cbb0a9c1b54e5b9a8e194a72cc3051caf12e460c4de58662379272ac2d11ca7314439342af84b20aba728c327071d393e11582291761393663784fd0e161c8a19dc1870675392e2f085e503d93926194831e9c8f0754143820e8de31bc437e4e45984a0f72721c45707b9390629685a89c7f15947114e3d885638be1cc841e9bcf17fc31a4dcf89a232026c0c32b0c3d35b626281349a73064c3384b87874e179a5bdc0930732010c0134b7789a6304a5b6c27f04292dae06f8108968b0f3c02085469667114c2cd83a708412cb61938de69653087c00e80a68e2b1c540ae4b278bfa18ca592cd3908111fb624c848107a11eb625a8c728f5317fc1a58b768f47149c6b18dcf0b411e7620c84348ef314943bc43c7866201ec13743b5876a0f1c0134799896631b23cac06500c635b2169c0e705a519f633e804e8eff137c28047798b1a15023afc06500c2136a1bfc4670a410db63a486bf1999072e5bd81cb0efe1e6415f809d00260074030821d0ef20e14717875f0f460db41bf81fb0f2a1e7407382d11c6a1af43d48cc1025a0c3c5b58b2904622e1a3d1c7a30fda1eb23d1c09f0126019402f84f30f4610d421983bd08ed1f5e16887bd8d8a1d4c3044385870a36023dbc05f0026018c00e820104e11dfe3bf838518591e765998b2d06162c923bfc32d00be018c1374765895e12420e5c79d0f7a2dec18287b70fae072c3b2832d0bde027402f8063003a018410e877f0b0a2d1c3a786ab16da07bc13782a106e60e0c11b8b2d164a0b645a2815102aa2c9a5b6c32d16d91ef618287b70fae1e7419687bd0fe61fb6322861e8f7b039c3f687490d7e1ef45c0c2bb05a1072e0e58b810fe607bc71e80e70f7a0aec16986c50ea61fb271ec32d1c77017c030817c9c73017c03080f302f9072e197805f00c2072a3f6cbff094a1fb271bc5850f192c9602f8061164a2cb25a8c6410c3d2d2e032806109ce136a599c06316962ccc0a9815516a12cce5a5805f00c62c3c0a88b32968f161430341cb839605ea5a2cb45160a054c5a34e3580ca01846c84e2f865e017c03081c302f52e06197805f00c60184136838302f51ede61787b696db017c031827096d72e0416c8b6c96530b641148b6c964b2ca416c8b4516d6055c5924b7b8136006c0844b778c8218da5a4c4df0991155e2ab85e69653017c0308b771692055c5944b4b80be018c0308b2b16f2055c5a54b5384de027404982b4966b004c00e8200904f019403188271ac62082596c05f00c22cd459642dd8bde0b7259ace2f16a6055459a4b2d965a2dea5a6c6c516990b7616e86090c9b19343a94e3388ee10ca676c02b0e6f01346768736997332e416e4e31813a024c1594b4d8ea6181a596cb4d02ae2cb2717c15102a62c5259bc155166d38b614981e3043d))) (q (q (ReplayFast.packedGroup 6 0x194a2b7c56f0bcd405e76e9016a09311fc2418c80a02f2ff480b8026a08f14ac0fb8542a08b065c6405043827a03ac0be5041833605da81fc02702763e9a81ec0f3038a12cc28e81771b9e124a81dc3c9086d40e61dd90378902125a81ac06100c60c8a819c61d02fd40a603290289fe704f47f950318516094a817c0e71cdd40b614582910b4540ae02285409933028464c4eef806a3bba6d8c0211b6140a61cc8026a04f002437c5025819a03fa811c3a5083d40862598498a03f17842a346c18d820b3a80ec2f7022a0bfa80dc299043d40667dc84dc827304e426c5017a01203bc19580e5827603940898178a02b1804809d00f0bcd4006016804c9c9f40047278ba6a01f0b0c8074d13807e344a808c1a7024d40061189000a01f0b14013500d8536087a805cbe504562f5a804cbfd004e03bc249500782fe05f40dc8c80a00b01ec21950038bca0bda800ce4f17813ffe165839a9ffb035c06c85e69e4b03742f341c183823c927fdc235045e2f027fcc17b023205f27fbc2bd0576279a7f9c48709b13fc619b8d549dd30cc429382470b463fc409f8ee90c620c827f8cff31fe13fd61988cea9fe730bc29382470b4e01942d1833100f63c0c1e3841704e20a440fb82b50186009c09d817a9fe3149c1238c130b4d3fbe31685e69fdb12047f5c3b709213fa62fc8643097631ea1bfc64309760dfa6dfc643097e36fa7f3c32b06b204dc18f4d2b88ce34aa7c3c3571f0e0c72231c46b08c6029a08fc11f12e53ade20a80268a5f14bc75b4fe5876e125a6dac4a51b691976376865c9fc718f477b8fd909e13f8603b817e9fbf11547b24fdd81e612e42494fdb860618627ecc63d18be116477b4fd7877a3e727eac45109e13f4e2298b8708493cae2308f2a9b2304fc6c84f0b86563c2a7e8c3a307c53f3e2608fcd8b2236826dac5ed1b69185e29286169f9716ac26f8f649f9316144654fc788b213c23f1c5fd0c69131e3f184c69f8b0cd47994fc3854e22ca7e0c03f02f93efe2d58f649f7b0ed42a04fbb85ca0c72314c3470c513ee622884209f6f0a6c10e4fb589be18da6f8c5251be13ece00c8077079a3c7a719c05f00ca024c04f8e329f633b7418e4c6589723682040cc65010205f27d7cce909c21f8a7d6c0ef092d3da62288f689f5726d427089b29f53160c2c288bc9f4f0c7c19080631db93e96030806306413cfe22c8c1a9e1718f430f411f823e0f244ac4edd858e0b240134c558a5607b261fc2851b15047e7d1811e8c530c8418f80630bbe315208fc11f065636043148f0b1f05047e7c189590bca178476e832b19aa047c61f4f1f9e7e10d20b2c4470849047e0798ded1b0218f42ee862102ca047c21a4edd86560b041aa85ff1f260c7409b8f1f04a23b747124f1f86aa0b0418e80a5052e13c478f4fa388fe3e0a62ac641068e31541908f87852e18d2503c5ed0bde281a785c5e5063a0c7c0d18f0b014a13c276ec5e50bba0cac1aa831d0cc20bfc76e81151f0d3e8618e859d0bcd188632083470c6d05960798497090236043208621084a37b42238437023f059408f4f9f873210827cec0f3096e1262797c47b0bae3cba7b8c3431ee13e6e2ba8f9988ae0f6a797cf2f092d3e5e0f081fa9f2b12e47c3462185823c7c7aa84530c420e942124f9385820d5418f4f9185820d5418e4f8f8bd617bc5104f8d88ba160c1fc4f6988a63d9631e8f6496ff0c9c5bf86411ed13e2e01d807c9f13039c2508e6f9cde182a7c3c0f30931056e24b80e702b53e1625284a915213e0e07984969f0310ac24c4f7f8c0214c42f34f7d807602fc03e4f7b89522a32788c1af1e213de62f1831c9eef12dc2494eb98c023ae27bac47f1ee7011402084969e173c2c1284f7186023b72324c6490c0d3dbe16083249ecf0a847b34f499e921812785c52b1e153db605e807c9ed706bc5734f69868e3b822bfc57f094e3da20a0c14106b213642ee86369ed33da430447138e261d1a7b4c74f0e5e153a6e5c1ad1b951ec62a48543079a1ec2638c33518e1399e7338bfe9ecf06b41b54f658bee18ca7b1c1cf0a393d8615d82ce970f0e945c34f5f88a6029a7aec32705820d0c18f4f5b854209aa1b4c6950dd606bc1948c35063a04ac19a8db706d2019c150826e9eb307bc1674f57888e10827aac3550bfe18da7a9c39f089e1082770cee10c6d3d4661a8f4f863a06840a3411f860e047a733c2bb1ccd3d3621384470922120423f84249e971afc7a14f498e921c5c5fc4f47888e11da7a2c09908493d0e66682d1057627a27a0cc770c153cfe2128447086d3cf627086cc8c43114c3108b8708493cee6ce851c9e7306bc79bc45d0a092b7625484a715b93cd619b8f049e6718f477b4e739ce6152278ec0a101463c723f1c7170fc53cc60958dbc9e5f039c1684f2d866a0b6a795c469014d3ca6321861e9e4f0a841b54cf199e21822792c1b9014d3c8e1d384249e3f0d5478f4f218c8218ca78fc5ff0c753c7612b802508493c6e1df87789e330be478bc19f01b6051a78ace670c152dfe1a38b7e9d07162c7414e6f9cde1d22789cb811bd337a41b54f1186d6336e66d86068e47316c3914f0f832e0e3a763cec7024d2dfe3208b7e88f3141423c860a98c736f46318cc89e1b14142e6836a9e1707742a34f098aea163c1ed4f07877e151a1e0c3c1086d) (ReplayFast.packedGroup 6 0x43fa5a7cbff18ae2fea598cb31169d445e3c890f10f1937761e18ddd0ec9213e3ca884e8ef30f0c04f801f0ef20f8a88ac3c9209d444e25a8da0a2230c9c81a510f803e0f8a720c06500c6390287fd0ff22154436117823504662e92885c85d21e2214a719ce33077e413a884c2c12069441e0318061058230d27b7c06300c20d547b7510582a606ca881c06300c2440269ac06300c234d2880c327064143fe2bb8c64a1fb0ad413650fb896a377a87cc02500460b2a75bc47f092e03d40798ebb01da3ada744c3c91d12335287bc023090a424e26e909309ad43d60798de49f4f0ca47d382431f613e9e01381431f4d43ce2938023048e0b246e48d63186a114c0a1841ea1e3018c0328d629e030f3c78050ef848e0ca46a090ed84e202fc03f4ff98a5607dc66a4f4d879201ec7348d9b1e9a3fe478f80f3207143ae18d85e69ff301ec194813f1ff143a620985a0a1cf114c26b50e589a6306a108c1d504520842871c5ef169a3d82870c42d1b59437e05b87e49ba717bc6e950dd839a148286dc60105fd436629685a2a1af14b42d885a29eb70cdc5fd836504723d6a1d2c3a5099e10927a0c0e7199a12847a04ebb89ba3aec26b4d4b802e352a86ac3c90a81434e2d88e628c2f18f462f86171ec943460f78cd4a19f0f242484e1388b2384a866c5b11ec93bae20c8eeaa19711642288da6a19317f42d885749d73403c75c42db84160b6a5d5cbab045608a45dc4bab975608c45e341b589f206d2863c0b504ee19ba862c025003a005c1958fb0a187427411886b6988717b42708c42873b03340c2839c8de30e5420686f1075943062f78b46a17f091c190831d0bc6038476c85a6a17b035406c84d898f3018c14b8c78a1770a1410950038bba400a85cc3831a4542de2df84590c6d42d62f9820b1f1d42ce22483e099972fec19b8ccaa1631904829863696ab1464062851c969f2c745a7815316a942b685790ad122142be2c28579121942b62be8afea13b00bc84e50ab846a014a854c02f00991ae634e86b8a14f034407f50a581a204ca851ce25049d36660d083191b3142867128c4c8d6f1adc154509f8c06166264dc27b19354276118804aa1370fec66f50998056013284bc645096604a428e812109260c040d38b6a9f3f111c7cf5091802a424284ac2bf061d424e0d181448407011401383bb04052cae02d80591655424601183d08eb72c545828b07161a1d6c5874fff804a008c7ff4ccf8a4a333a149c1e305260872847c44f073e0f8a846c4450b5d422e20c84dca113139c26c50878536088a27fc4e109fd080e0228202874f178426c84dd074e3ee2842cbfd09210d260de83490711420e20e84d69b6f0afc6db83370d1a33041875081808a40a26e2c4291b8941fe32184bb0c29317662e84c89f8b137c7e28366a0fb13145c44caf832e01840628caea0f7065c0a250798aca361a83bc02d019e054405981330d0a0132769ced307c63f4401282eb044140960c9849b204941d60318293014d094e0678183026507ae129824f03d61682839c0db1db10dee0c580fe86e30dec1b8861ea0e3149c2d14555841615527dac3351f6941be05a804ea0db17b43de506b81ce2152834c52d1b91419e3a986eb06d641963a8872920c71734282431f86560c7a830c6411811417e0968ce8a0b719046e14f7781e63dda16dc2bf05b5415e05981b1198a0132758c4b71d613e3e15f833705b537061948dc09eb33a242a34ef79b92091c7bc4eb18786376a705c3c30ef137a62b8900c9b3701ec21a4d4186523ac264bc4031c15153e31e854e980717ec6014a218512325a4f5c1871b350e06060838091a709fc6a046178bf2185a3f2c3eb0062013239dc6a70cae012c002820e8e3337a46664619855a0aac053454f8bee18cc14e8ef686ff28044f58f8f1446317c2d5871908b6415c4f984b30c7e17dc30a857711a60a9c2e8873d0e561cec35f8a0d1dee261c27586190fca0dfc23185bd144216542f8854f0a4617547ac8cd49f1f27ac50687190c7e1f942f6905b09be139c2758a1308fa2804233846313f63e3c30487470e1631bc510905d8bfa16f431a505b896618646eac63f0a3927ae25986190c7e147482b89f3066a27ac51184b30e32280423389fb0b0624c46ea850c93d7234c259863f0bee18542bb871908b60a9c1b289310dc61b9c38b864b0ba216ac319850d141a137c27383290662284c4f5887b20b311f409684c8a0af33ac19689309f1f129c5064dd58c3218fc19883290a3a21ec4f584df09ce283450985ed08fa04b43038c5909911c6630c863f0edd186631f87e520ae18643198b3703360a7438c8c79818a331a38cc7191446186431f84b10a311c6682b8619166e066c31f8633053a073c4f98335035a1f940e680a7089a16ec28c84a11ba9186663c8619144628342f684e7142611f426f81ad0c7e1c640e2887a8e331c64264812d13d6373449847198e321c743a586eb0c0e172c1b54c79839e27ca629cc7918a6333230cc63f0a16415c30c8a1d14020f2408b84989bab3e3c6ea50578bee288c2fe8a210bd2177431f85790c0e1d2435f89311b9a27ac4c38ccd01ce415625984929ba7374c3034e138522384a829c34f069a029a7b1c4b31ec541460d784fea09f017c0328434a09b14a41dd8540a09740a426e46858d0a)) (q (ReplayFast.packedGroup 6 0x2c5401c80a100961944356823b2282058204dc1610142026c017803116162c5c0ed821f043a180417981071be9058601c8b050cda2c8c0d590ff02c1288689d8b148707159410f41ab960a00e40c080a102c202cc0d58b1d07060404615865700a6012c1fb802f115b2c8471f8b0a8cdb37a43368b05035a06ac090466d83b6078c58781e500720254584819703362c1c1928b1516260c2c85c826d11590586584819b162a067458f8197160e02840b0821d1bd20b5c5918ca3088a0a2433f866d072202d451041619612066c58a8197160e00e405180a1013607940ed81e3161e0c9418581c1037a217c46a81610d261ba44568f2704d906ae0d58353a23e2c8a0d5c0b3007206048c890ff182a0004001802f0d762c2c13e828303562c441a98b0e982b00e487f80b30302305402580091c51305601c8181016643fc65e8ca5160e0a240d08b14870700e40508b1d09362c7c0d1819d2326447c5838b0916422c8c0598e3f21fe32f40178b0a8073060405080391c4638b41118b0b21862c3c16b823122ae2c8c02d828316222c14589838305ca36247698b1b161245b405b81971bf21aea01cc039231108ee10e829303a608ec5874383962608c4588838306e63b4c5844039812a0284119823516162c4c588873f05d20b945828039182a2c228c9c1a70352067458280391611430e585823304622c848618b10a32310fc2218b1b1632463e2008c2294432884588518d880e343287fc2d70142087414981db161e2c2c02d828321fe0b5c0508223007246262b28b209da700e459080a31626159476950c3812a02842af8d77056a38b419682709a13016435d41ab80722c840508e3e807306ac591803904663424585403983562c8c01c82d70ae2421a01cc1ab164602cc0c080a321862c2c0178cbd00962c1c3288653034619dc3778b1f020203f424d800f163a15c47078daf08022c5c01c8b1aa18706ac6848b22a04f1cfc8618b0a835706ac8bb4cb3a13a2c2a0d5c0b303562c1c0d18b1f088a46240c080a1013632cc1198b0b1626076c39f8e2705ae0bac170856b0bce038c6fa8b1719f638ac813865099672c7c2228cb305ae334c585874d8e9a462e149805b161d32ce58a80b3030232cc1c88a208dbb02cc1b182350dba0cfa684c0a10ae2388a0f3c259056506ae0d680f9025606ac02c9189014616ac684802503ce076c0f18b0b07c608cc2b9874d18fe110c1d28b189a1303448c480a10cda10fc2218b1b163234241cf81810146028439f82d71c562c5c1fd83da8cdb034402c8181014219b28c4c0a1010a0a0c144827d161e2c5458881e3034a06845828b0706a63426585802f0466342465e435399a60d4c70451878ef2029c1479176a1ff066c0d48b0921fe2c7a1d2c5a3074946162b8910ca2a30a0c5918277162215c48a85183834a04228c0c27b05122c4459180c7089a346a8bfc293161d45f621d8395081945ee14d84570b7d45e62e18b1aa2ef171458845af8e4216ba898d13108e545d63188b1ea2e7170c590517183ae09fc114820ea2df1a8402751518152031c58d80c3161245445868097043e009404c83e2a2db10ec8b5d08f1631454602d818504fe08a43a68e71087a10fc58a9151163d45a6584915905ae02a409482e906020b9c5868b15050a061c37c8d8b00b62c2c8b3cb0f22cb096415851638612053c0a25161830e09ec37c515f80b60a0465b5159a2b645648aec11116251d6e043808d087610f421f8b19163e2c8c032908f1c261d6c588515b822a2c4a8acc43902520ba417682e305ce2c3458a915922b608bc58d8b21087e2c8c2ae8fd0a2b30b5c0438439163a04a417682e305ce2c548ad8b1b07e6014c7e886510a9645628adc2d7010e10e409482e905da0b8c5868fd10746152c6ab83fb08062c5c5908cfb045e19448accca12175455e1148b1305d22c326fac39b1be945562e78b20a2a7171c8a8c6311645453e21f8b22a29b00941ed514b87062c4a8a4c5c71645451e2e38b1aa28b173c5885143816e013a8a0c2e9162544fe22883a4a27b041417c513b85ca2c4a89ccca3160d0abe04c8295055d39e602d8e78a26f0b5c89acb0f1bd62c1a754c213195232840008ea8a26717145904f9f884e3e7a898c427162d44b62698c36a233153433e91189a4b06540c68b1f09a62c1a33ec001001619f23adc54b0ae215745868b2104f208b43bc85bd1a4a2c6c1fa912d0eb62c62896c05d087619a23adc55d16422c6c1fa8571161a08b42a5819d0c622c548968b050eb60b6458b90bb0d4236a2896c22d0a9644b416b90bb19421944855512f8106014a3adc3970ae22c342ae8b210ef2384c588822d225e3ee45bb859f0c621d6a897c55d16421de47098b11084e173c58d512d82122dac06e85669a2b3454582512b865605fa894cb13224f044458481831bda2c1a2adc7790b86171458d8b11051e34a22abc55b0aad44961ff8c4aa2470cc4037817ea24303cc6f041b1816606c261ac3291869447e22b8de90ae200941f1511d819a1aea676c0ab19d9446e38186fb08194466143822f0cd1443622b83e2a1ff11143a64bbba1fe2eec1148bd6a1ff08bc1198ba6a01712fc30a4c35986a068418e4e37837e147262bcffb20152ffe0708144975744345d54779a1fe38dc3bc90ff17fe16143c14bff8b06) (ReplayFast.packedGroup 6 0x2c6421c8059062619cc37f8ea1098a115458f4ea18872103a128c25101be03742b38ea09d870c4c0ec830b196a1a8c75eccbb19cd3a861288023221938fe31585e684a3006c01c8251015202dc0538e2588922c6a128cb2304a2036c5838059062606342b98b0d144219cc37f86710e42008c7128b1f1c7e1534590908f07be32cc58c83ff1636131475a8b169c7f0c4c8464e258046359a510c44322d509462fe8b2301b62c1c0c683350ae62c3406f80dd062600842f3852d04a22c3c0ec830b19ce016418980cb0d6632ec3448cf3026a110c2618c371631094612b8e4904a115ce8a08a208ad715ac2b985e69bf3008c8c24a2180420872189c31304ea008410e83131bf22c8c1448a209bf30c4c13a80210d1715c410f456f8ad215ba189c08504ea032c011801500362c34143828504f209fc5918b1516222c3c6fc8e2506123b7418c8313160e1a2c7618b0b0c6216fc58f8567090e109458c8cff0d0a35b2345cb0d050a2c541438b2322ea2c3413f8b0f050e2c8c2cf8b19050a2c547128319160e0c2413c8b11003637e470b8b09011e032c01184c51ada1a1c34586550dfe10440038f9907ca19aa712cb0d04ea09fc58782871646008c01082570b6244326fccb0d050e365e22b8b229aeb065489382e71629352e0c98189160a4574584437b887a02dc1bd46dd804a0f8c847910d07be2c645918455163e10e48b9840507fe2c7458b84f5072a446c3a241d38b56074c012854b0a621b7416b8601043215d45868287042a32843288cb3163602dc3f28cff162e2c2c29f83ff1a96308c2194cb38806355a36ec0210072042236dc43f08862c6c58c80651a510cfe584818505ae02a40498b11053600e40648b1305ca2c548c083630dba0cfc59086db0abe19547118cb29aa7064432a80b722be2c3c32880090df20a1458685711c590d4e0c880b71a120e6c32886550cee03f40048ccb06a50e6e05b87e5162e0e6c02683e507ea2c842b283de9a13064405b8001000600bc07e8b0b195a389c2b88b23199710fc1448cb6998f2c3c02d86510df22c4c64dcb1503222c140c38c4b82222c223a0c22b20dd1cee1b18c9a8dbf157484746818522331a335c0b30099145e141823c86fb2c44590809b8b8a2c8a01cc03901362c6c05183f307d6041e6658b1c8073026c58d80b700722c34083843f087a10ec5918b1f1632069c0d481a3073e2c1458a8b0705b21d04651822f18562c8432b912504771f9458b410781362c6c05b8039161a041c02c800100122c1c0cf81a1160a2c547648d9e820f026c58d81070b922c82083c1071612026c58d80b700722c34051823b164615746c38b1706fa0a1458a81a9163e1f9427c8d6086fb028c11d8b230aba361c58b809b163602dc0c0837b996e0bce32a87e48477026c58d80b700722c340c080a3050e06ae65b86550fca2c5c1cb8d52820f026c58d80b700722c340c08199032e066c5828b15160e37e414282d91a11040634086df0955026e01c8b0d0302041c590809b162a066c0d081a916122c1c58f80b300b2100c0808b13070e337c5888b1704f208ac0188ca4820311142208b2305e62c6204dc107164200e4586818101460254050828501362c140cf81a703322c1c58f8b0900b202cc0808b1104760dec34b81aa86f7060470f86f916321114591840305e70e7c625423b86c23622080c09b160a066458480b3034e2c7c0838b2100722c340c080a3012a08ac1b18101035706dc27984f708ee101c58e410181362c140cc8b090166067c5838059034e2c7c01c8b0d050a060434b869d0df21cec2a5823a813700e458682d90302028c04a80a1035619ac04d8101160e2c240d18e85163e2c4424d8b1306fa2c742008ea0835700e458682d9050a0604050867f072232440d5822b162236241b0833e835700e458682d9030202847388ebd191a02d45858b0f162209646cb410780722c34117810701662c240cc819703362c145838b1505b2026c28b867f1856001464886570356152c85d41079c4a35d458c805d00722c341178741163e0bcc051837b163a041c67d8ccb9b5e2c5a083c05d00722c340c080a3012a194432b86550cee1a0c70f869d1c3609fc13c8b15033606940d0810716122c1458384771bf213142798135199606da1bdc039161a08bc3a08b1f07ee0dea712cd751632017401c8b0d045e1d0458f82f307ca100458e837b80a6194432a86771c362c540d281a1160a2c1c24d8df906f535d601c8b0d045e308c1f283fb162e014c01886530dde35d26f4c22f050e44626bac3fb162e0f941d84c159c4a095a336c52d0b3e15d2179c039161a08bc0518095010e1d0458f844116320bcc1f283f122610bce3368b23010e0bcc32880528e8300e45868181034e06a45828e71162919b6043808f00722c340c08445163e069c0d48d1516290bce65086830cee023c01c8b0d05e6152c65a820f04262c3c0e9800d0cda2c1416c8b15033606a45848b1f0e82110424d8b191846100458e466d8302028c050819f034e2c1c58f844116320e7c2cf8257084a0c246ba42f3810e00e4586818105e62c5411d8b1f034e39c458242f383522c7c11dc44122d506ae0258051016e0fc458d816198222c5a04dc199032e026a083c1a50342026e89c8b048073026c0b08199161202cc0cf8b07034a)))) (q (q (ReplayFast.packedGroup 6 0xc14090830311c222f407c88cb06c60aec16885f319710dd61f283750b2e184c58e433f812e157c11182e9067e2c121becb2116260df458e84070c2615742cb437d96422c4c1578b1106fa044458480b5089a0dd402986590c8e0e1c22680390026029a1c3c29d0d5e2c521bec44d00720df2088c44d00720314088837d84562c3414d855f165104462368b1d018a02d4226838708962c3c32886ad02222c3414d837c88db0314226918c88971134029837587de2c5c2ae8d86822300e46508c8d02222c1416c8b15053a0dd44694387807231e21bec0390abe41d47118b0f1bde2c2a189c39722490abe14880c71b1230bc159423ba2962c22041c0b31612457458280b516220a34586828f162a0b641178291164615341458b0f196a328432886a7185602dc58d808301fa000c02883e507e2337c58b409b851a026a11acc81160d08b60c48e1e831b100c5908779007234a48bb40cb803a2c7c2208b19073e10e46c680f90241021e0638680803b004c01c80870522349a009c04f003a004c00f8779164215742018e44810f2c24588818d087200e405380cb161a18c419f8b1506c60634043808f204d032e74280ca831b0a6c14e8b0d1d0a2c52071c45121c9037e0028ca481b7112c28384f0813744ec10e404f81be152c02782d701b62c1418980230036063458682d9162a2c4c04d8083032606140c58b1f16122c1c22a83751bd6385c5878b1103b208ac1078ca10ca2156a04dc0db160a013c0c68b0d16260b6458a809b01be152c16b83130046005400d8039045a08d45888d2906e62c6c1af80b70bfa3b7411d822f164215642ae85e71646038c58380590b5d08ee011801b01b62c1402782d9162a0c4c06f854b013608b416b8039162608d458883731a522c6c05b8e79161e37ac5838059191e19a40ea83e516160abc1ed42358136037c2a58313004602d4115823508ae0f6c1f2867d0cd108d659185c516422c8c01185c719662c6a116c28f052a2c4458780b5045639e20c6c0df009e0b5c01085710aca335c1be409b813610e406f804f05ae036c582801b004200e40c68097045a2c8411a822f1622346c586422d8aca15745868b2305b208ac21f8b1516220e1c58d418d80720874586822f04562c84588855d0db62c8a04dc09b010e10e4011855a8137013c06d8b0501362c6c21f843d16462c7c0c68b0d05b2032e3188b148137008c21c80cb011a036c58286510cee03fc1ed804f007210042018b1d1642126c58f822d162208d404d846d1d39026e3288ca10872037c11d8b0d0ae2026a11dc0df0a96013c06d8b0500720b6465a8b151bfa2c3a116c0db160a006c01c822c81bf008c06f83e2845b35bc0638b151a360b6458640df81b62c1418980cb087211542278449163e2c6458d819300ba02dc6558449163602dc06d8b050872115458f81930626113c58c805d0df21944011849b07be2c741fe823a809f013c22a8b1f01b62c1421c819308922c6c05b80cb0626113c58c805d0d75013e01183db07ca08b46158657009e2c3406f8b11016a094458d80b50fca42ac58b8557a0f22c82128c40307f62c8467d8b16831b10fc6fc8b2281bf008401c80df051a0632027c22d1856195c33f8c9107ca0c4c2ab804f1622021c06f404f87ca0c4c027822f1642100c1ff823b1635013e128804e8aaf08ac3a08251800a0832116c0db160a008c01c822d162a0944046818503162c2458380e101c60f8c2ab85671636380c5918403230e2c822abc0df1622008c1f185672291094606d8b05019603f2116c0db160a032c0c880fc831f08bc33e8ca881bf036c58283130196008c0c78291051a0a3c1458b23161a2c54587819100b6037c65b80b716360f6c2018b210a9a2db4648867f1b3d063e06d8b050626032c011801b0072029c69480a901862c6c584818501fa1aec61580590002195c583804d01c2038c1f283f518522c820c6c6db0d162c8a06fc6a51a7e2db206dc023031a2c8c8868251031a2c8c14d8b0d052e2c3c1488b11053a2c5406d8b0701be03742a58557164208b4761418d84a2037c06e818f16220a2c1468b0f161a15ac351818d0a9632d41178c27164106362b580db160e063402c8313144233cc58980b3189515ae06d8b0704a2063c588828f162a0a2c587830b051a2c340ec83131d79063e12880a501be0374011818f161a15ac1f1418f8456063a2b9c6691a1e37a42a580311642361c58b455b80a60f941ed418f8046063c21f8b1b196644ca0c7c0b5031a036c583805906260944052802307c60f6c2a583e50cd1063612880a5012e036c58380df01ba008c00d818f031a2c7c58a8c1f164600e48c38b21184e0f8a12bcb190a96423a128c257164600e43398251162a037c06e802307c617f42f385590ab62c8212bcea7003600e433980a70152094458a8573161a036c583805901be037418980cb0046008431686310bce2c7c0c78ea11632110433786891ada0c247648257161e39e42a585be9d9314b48864ea7803600e433980a70152094458a8573161a036c583805901be03741898023045e2c8461483e507fe100c58b8b1b006208ac5888e171612060c335837b0ca22c7c37c8631229d16be2d786709d43166c75346738ce602dc7124387870e2c4a339c251162a19cc58982e7224d19ce22780db160e) (q (ReplayFast.packedGroup 6 0x20e58e83f3009e00e408480130152026404980c302520bb417191691fa20e8c32881d3004e00a4026404788b6004c150915d0191004e0b0801308aa352c58f401382c2037c58d804700262c140c8818b03262c545838b1f00c2307c8a4401381be2c6c009804701062c3413c822b009e00e408482d703961944650820d042600142a5908f1a862c6411d8b168397037c58d804701062c3411580b50222014c58b83e5197d058606f8b1b0026011c0418b0d04f208ac05a8161162e00c41f58d0f0cfa017412b416183962c3c0318013008e020c5868279045602d401c839702c232dc02e8b19089e029c14b8b23046a152c33e825187ca308a11ac05d1632113c0418b0d1b0e188c2a68b2082c305841ed80df1636011c22b91488397037c58d8013008e020c5868279045602d402d8e79196e152c32a8111162e0e5c0b08e43229105860238083161a0f941ba411180620fac8a140df8026011c0418b0d04f208ac05a80390892037c0888779014e0a5c587805b039632dc73c86550a9636a40b041cb81be112401c81110ef2029c14e8b15052e2c3c0238083161a08ac14381cb07ca3234350912e81bf098c14f80de825f061458440df84a22c64224803904c6037c1438dfd161e020c58681d90026011c13c822b009e32d43518cbb0df6339c184840f098604bc11a40df84a22c6402e80df04c60a7e2a590b281bf004c0238083161a09e411580b501bd0a1e58a8195030e2c7c60b8b0884c72c8c131804684a3423c04180391962011c1508b2304a20a7c58a844900262c3413c822b016a013c2a58c2307ca100c33e833f021215cc3008d250cda30da128c39f089200e48c38cb31641004e0238083161a09e411580b5007210e4143833f162a37f458782ab1636004c1288b231822110c58b8b190062311402584030ca22c84650854d19690aae1558b1f008e020c5868279016a08ac143833f162a10fc21d8b231632019460f42518072004c5918443163210e40238083161a09e405a822b050e0cfc58a8dfd161e152c65a8c2319421944128401385562c7c0238083161a09e405a822b050e0cfc58a8013183d0aae0238083161a09e405a822b050e0cfc58a8039087a11142208b1b16462c6414e8cb0850f013c01c91590211037e06f8c8e839706441794083808e020c14d8b230396451a131c5c508062c820f3c50f01c5072e041829b1646011c68f91328107020c58d80390892029c00f87791642159420183788107011c1508083228a2c82041c5650ab5011e58880831642098c58d8047161a0a342b2846c808f098c58d8b1100720a1c023843f08762c8c58c829100ca029a023c2ab050e079c587827f00b62c4c1318b1b016e2c440238039196e1a945b682d706f62c8c1488d23014e072c1b9910286f72c4402381e7161e09fc1318b1b016e0aac02d85ae85572c4c5888d7119350a1e0f38b0f03b209fc5898263163602dc21c845508ae2c7c59182871aea064c582428780b619c435a851683cf079c114856a83cf098c58d80b71622011c01c8b13055634740f3843908aa113c22b8b0b163e2c6459181d500ba391c1438c9107a6323a155cb1304c62c6c05b8b11008e020c5908039161e016c13f8cb50d4a32441bd82ab014e10e422a8671163e0f4e6ba8d3916090aae03282ab0f1d0dee587805b016e0a441478b23162a326c66542ab8ab215742d4879083cf079c5884263962200e40418b2108920dec58682ab1a3a2c3c0ec840308ee0444591804704c61a8c65d851684c70ac48b88b6d16160b5c1318b131e520c1a1bdc28d0aca2ca2179c2d722522c12155c385162508ee1f5839522863aac32840478a96020c590823b188a011c58d8c97182210d2023c0471a462c8c2a5823b188a2c641558c85162d0aae221803107d61bc211dc0831642011c6918b2308060ffc58b854b211e2c6c21f80b716320e5420682f30df9011e2a580831642011c6bb82b31646029413a828f0516361c58b80310476317c2cb423b81062c841f28403163602dc21f8cc70cd608ea023c407161a152c0418b2100720aac32c8b1b0c5a011c587805b04fe0dec58f8455221e029a1bdc3ff162e352c1bd404781062c841ff804f0072096468e804707a61b74612462d8556020c590854b0b2e00e431684551f7e365a316c62d014d19662a58b210072112469484030c5b007c1ee44078a9600e414686591651020e3bc80830a9618b458684070cb30a342368e248c5b020c3bc80390a9a18b45914647842200bc8b740838ef200e43238083045e08cc5868b0b1626346c66982eb1926115431d40838c8e2c8c3bc80390cb22c343348d1d014e2c3c041828f00b632d458a86a51942194402983f107ee2c5c58e8ee32322386c58f46598c8e2c8c146877900721962337cc7f043d19a63bc8039014a196669491788c8f1de401c862d852234ca2b5cb111616079e14581e686770cec0a2446d88da115c59191730ab71b741c1446d870e00e4594444b80721154225828d070e2ca2225c45516220f8c012900d2291101e01c83871a350cee184833a870f3b5c0638b1b06fb2c4c1a9c2d705d20b9417582e1160a0d4c58a4375845602d468c433f960a064468a42af8a4e151a088cb210aba0df41578b11164211345898111067e2c341158b0906ea1d6420188ed0b2e) (ReplayFast.packedGroup 6 0x51a117c03b00fd08962d3827108a638f2111c57b1d7d0876012824f04aa0a5c7594213806a02b40a986630265083e18c8dce841b091c194827083ff07fc5ee8229177907fe1178233175907d62c28b47054e33920f2c3cb092d075611c830c831f17b4568818d831a17b42f785d30bd218fc31a8a05066a0d541a58a3f14d6063c56982a706ca1b8c368830d047241c456b41cb866205e20c6c18d0395074e21b8433073210920e5c5ed15ad06c673f831c835717b42f58ad4831f17b447f418d8bda17ac2d88ad4825f019414d8f5e822301942288e10820f119c21b40df8b8217342e48bec8197068c7ea40c9a01a168a04dc32f064e0512047c57913c1023612385a6811710642d34089885e10d4041c0c100f9013e2f185db05ed011e21e81950df100e614e8e1480530cbc1c7401383424102006c42910ae00647ab400b81763612004c0bf04b63832002c4131b4d000e00482d7001a2c340238b050006004c0028cd3161645448bf4009800a00345868003008e2c140098083162a002458791511616076c04d400981062c540068b0d0012011c582800b002602a402781e300722c1c65e8029005e2c2c12c81fa8107004c0638b1b001a2c340048047160a000c047808b01520a246848b23009619446a98e6c8073386489182b6801b0034589401d860e184c090400d802602a40068b0b19fe194c34f81d5001200bc0fa400d80060a1458a827916220dcc13f91668013000c0048b0d04f20a1413f822916222c545878b0b16260dcc8b240098006023c00980930072002458a827b23022c4458d837d031d002e00980c3000b2c44001827b162a09dc587827d164609e4586913b0449000e0098003000a1d6c70140058006002c00980c9000a2c640238b05012e308c0c680cb164500160238b0508861104002400b800602340238b05002602a404c80970072031c36d8b1b164610f421d800b163e2c64586839f0c622c54738822f1aa22c82005c43d087e2c7c591857108950016591801d163d000e0058005161a000c004d13b0026025c1118c87161608cc8c44003808e2c14001812f0006011c5828193163e002c0028b0d0012020c588801322a6380a001c00b000a2c340048047160a004c0548ca5000600bc35d8b0b05ae0442004c047160a004c0548097009e00e402d8059011200040048b0f160e012c0f183191c32194415b867701fa448c1b88d5a800b003400980a901be2c4408383610d6e003400980a9009606ac0008004820f037c588800d0016041c0028013008e2c140c28b091c06064c58f9153001506ae0098047160a06145848e0303262c7c05487e500a62c5c1f98ee31639001600680130152026437c8cb7194a1944352800500a6083c1f2854b07c1041e0238b05002602a402d805901122c3c5838e9f0d51037e006800b008e2c1400980a901862c240c286a916260b5c1b9808300b6016489a4083808e2c1400980c3161206140638b1b0152026437c8ca50ca200c46a48106801b002c0238b05002602a404c822b045e08a45888b2116162c4c06380c306e62c6c58481850356011c582801301862c240c2805b00b244dc041400b808e2c1400980a901322c540c8800b1622031c58d80df161a0b64738822f1b162c840068b0a81bf011c582801300162c440618b0901be2c546698b0b0e9a063e6698b0b005e004c1c38047160a031c58d8191015208cc66b829316420794587856322be19541cd400b81be002c118822b03622c2c0ed8b0c8017004c0548047160a2c540c8800b1ce22c32005c0df001600bc585811183b6004c04b821c8017011c5828b150322004c0548ca501be2c540238b050026025c02d800100162c3c0888b0b03ba06c40c786511942072c39f8b0c83970b6410641b18026025c115821d1619063e00980a90095044606f8047160a2c541188111161a0b643bd4111a316037e0238b05162a064400980a9009e0b5c06f8b0d0222016c02e8009161e2c640f1818f162e420458581cb1636031c0d841cb809e016c58781e300ba2c6400990811616002416b8047160a0644054837d036306c458840e38a16038a0d8c0fd192a42720c7c1110012000416b8047160a064400980a9031e2c440638b1b07d638a4026418f82220164583805b161e002416b8047160a0644009804f0072063c7018b0906c603f4671867f029e0e4419d418fa2aa078c00980970705044616b8047160a064400980a9012e1be465b86510d2e32b40d8837d031e2c4458b81111b5208c445641b1808e2c140c880130152013c01c8b1b1c06031c5848b1119460d8c4f58b0722c606c20c7c047160a064400980a90132024c027837d16222c4c17082eb02c22c2c01782311a1e0fd42ab416183b637d206fc2d7008e2c1458a8191002602a404c8e711b1608bc1158b0b16422c440638b1b001b020c37c8cb70d761944352800d0fca085458b854b1b0d020e00980c71636011c58280a900b6002458780fd03fe30ac58b86570fc9011e8ad804f007204248ac82d7002602a404c80471636380c0638b0902522c4417482e705da0b8c5868b151fa208ac13c81870a963aa2023cb1d009e00e4084915905ae004c054809907e6020c59180471622030c584812906a60b9c17682e3161a2c547e88285030e152c2ae818f1641020e04180471621))) (q (q (ReplayFast.packedGroup 6 0xefc2a0456b8bf615aa535cffd091a161a326c52b03b6150a16dc33705b6193439e4a3f80c23bfa510c9af0c75281602b805d165d27ae26784512045278e194831c93c32ff424b44958bc212524eec6a9092926be4d784f093af00dc1d749cf8c7e41724e3c5e7137b121c242802681fb061407e49af8c7e18d24d0c521033a14621c6c63f166e14741c68518932702342298dc8847b076413f823c930f0a0411e468584a61a1444049258a6a09142d148ed8652091c13741b183620c92469c0631dc9232602c8cfc915b126c2bd48a583420c5c5ff489d812a028c23b48938a6614d43544881805a02cc025487380b609dc65b4871818e11da42bc24720e120be03d8f1e8fcb07bc66444c78662131c44847a38bfe139c59b44c78662131c451477586b64172263c4c706621dd47fc87a303f22ff43e7c4b3219d1e8e19883c90eea33542f087a28a47433c2f08cd4898f148c26383311145176625b8dde898f0cc444e8775098e226c2ec8890898f0cc444883311126138423e8e0b1116128c292861d079233546a6843508ba102c26345d9865217623d1c4970a8e155607a85548f23091429a81ec8a470cc419488750a46224a2f8c4b718e917661e48ff91d6d148e452889d0a46039c2ec889b08fa1384451838f111611742518e4c8bb311fc24b85f11121148e45285230bb222422f8c3c91145176645188a707920b8a291c881199a1af462d85f1113a0af444d847d17f2176420588a30a46224445387a319a91e3e76683bf0b2d1d6e2cb8d788eb304b436e474d866e35f485a414983460522367c3370d9e1b723a0c5ef1cf51cf62f585810c0d1ce62c68e7483ab18742d88de703aa436223cc58308f11cd61df82ae8e57114c20f470d8336095a37ec5b51b4d1ae662e9094855302e415486b9036d1bc60558d588dc302b403646dd866e425236dc5e3058a3ef2365cb8d16f22e1439c8b6e8d77274c43881af13391ade2a383ff0a851ad61428281177d1abe59984d68d5b03748c1409f896e0f6c7cc8455013e005c2ef8f210d5a18ea04fc4b707b6027c3548c2308aa0f7c7cc85df0bca3c8431d86ad03ca369c24b83cf158d1ab605180a5013e3b74807835e8d5303b407a80268d4f040c75c457d830615f21c6c0c507191a960c19076882b105487b46a3865242fa350c05b218d1a7e05a90aa8d17073c84b4681845638721e9c4b707a519f63228f628ce715c48bd46718a5a4322334c0ab2131198e2238dc484a70544129434986020d2215bc63f056d065e0b181968cb3015c595414d833e0532316c0c121c118a6195903e8aff17b42bf45f58bf23c222ddc3270c51050627781408b5f0b0c7bf459187f611c2065c4d30195161e02086e08afb02b4882457b8316429a0dec1bd071115ce2238e948ac701840cf84648ab3177476544c188ce0efc217438f896e20ba0adc1af1d2d023e26089e3071e271c26089e30bda023c4eb84a50c0a1d2434787510e52056c2b1887282b7023c4eb84c113c612942ac89a1035e414428284ff09be11744e78dd7137a26bc23f812b077a056a2b1c08f13ae26f42b1845d0ae5158e4de84c113c617b404789d7094a18143a786f70ac60fe42b9cfd7135d158e26089e30bda023c4eb84a50c0a24943a487170752366c2058bf91f46273a260c63d137a277426083c91f2913064ee85591342023c4eb8873035e158c26085910ae5130626085db21a913062ac89a1011e275c0d785630c2a13042b9c8c9135e0a9c22e8e968ad712e47ed4563938e023c4eb84a3135e3f3c4ee4559985e2492155c6410555155607686248aa7334473e444b88fe3dda1e9c0f5078a12521c8c21903d9023e22589e3011e26bc1e9907f0b222772047c44b13c615644e388c907a60e4422589e30c8617d425f8dbf0c2a268404782a70b56317c19a83650dca1b2c39589dd0b16154c4f0408f811e139c4e7847d11920f4c1c8844b13c6190c26f89a1201615544f0858b13b9155615385550e6a1cac386873d18de0fcc2e845558bea15521e9c44b0bee278a1c8c44b13c60f4c22589e30aee41fc1c8455b8bee36fa2accc03130d155e60181088a9b2dac6b584928a2f0ecc248446d8966374222bc5ff1f260b041aa8f188897249404784e7139e271c23e85ed0c7e137c1c786070e921c5c2648dcd1816264c0968872881f308c21744078a4a3352047c63f011d0f4e2fc88c90afa27821c8c391135d0e6e6ed8f9f1bb10e462c388c8871f1614464438b866e42540a88f04811f12cc28e808f039e2682047c51d035a0e2c799863704b2278c2ff808f130e33ac49283291ba60cdc4c9438b8a3214745aa87cf071a0e2c7b289e287171f3c5aa851d0a320e3431985e9164e0e2c0478cda871b113401c438b9b9614721c3c35b1bcd0e0e23f8f751a790df62f282c105860514825437b882a0ee421a437589da16dc79043738b62369a1a9c05b193d0cfe24c8d130a410cee12681ec86170c0c72b42f3977e0c2c5e542ab855618da0eac33503a90bb62528e7c85d706140d942e388fe106475d849685b3157c84342b78bfa13a42dd8632855719041c6838b1c2618d214fc1450296068c26b429987460f6a143c2991ae5098e3228dc284b317f431b42579a7618da11dc4411c0108d6194824721e63ba47a8423381aa051a0cbc0d5032e) (ReplayFast.packedGroup 6 0x124c25b85170d5106960d381a50c6d34262f785eb143533ce6648f6113d1282e2f58a0a99e317847d6862494d712dc6ed4a0b8bda17bc50545418a82343a072c33101c91abe2ed86ae8a8334f4678860307aa33cc18385830a4a3c042bb90470ef24134013854303de2ff42a089fb0bfa3ea453585e71cce0374250812499e7160c69e8cf10aee14942a1867b03de3ea46848e670b0a33ca69ec583129934ee6688c6c9a67139c4528b36984f068c6134d0987aa3f22678c6031d810f562bb83d50bfe33c46bc83c31a1134c61dd9008893b11f424e4d099a1e14943bc8577209a34242a04cf187aa33c41ea87790aee343c2928d31208e33fc2a04d318aee0f54687852521aa256267dc53d19f5308661086328d5f178427386af165d34a68868d670c65349e1dc85409a4b0d7489e4d23a0e2358c2db841e843f38b410f4d1f8bfe346e18082f69a3300f4020817e838307040bf4d158a4a0e5c7cd4d138bfe205c31a829b05fd33fe1dd8cfe9973039c4f0428d97fa32e210fc21f051a09aa687c5831d8934267cd821919ff14941e782fa99731aa482a451f8146116428c8cb90a3d032671680c899fb0f0c7ce4cf1878612dc6784cfb8912179a679c8e7094a23a2678c577209a1de42a085e10a562772677c3cf0c49339e3bc857715a341341e48ad10a82338e29586a899b717fc1ae84eb0c6d319e8288fb518cd334e1d9900883d707ac2d24aa19f0a2a82668c47f1d75331e23f85e685f72ff480a411d823a044c17d4c9f86b6029a1a8c2f705f60d446c14c95872e3e62591cb1f092612441db86a8963f12045fe86a907961262553c44905312a963d484591cc5222622c8291014d11961808b2287ab42bc2c1830d07aa273c15b8779097a18fc4d6846511110e3631f838c91d70d2c47543d587aa180c76085851fae23e21eac3d5215e16145548b33116d0f561ea8aa89293040c01343d58c063b041ea8aa68faf19c460290d687ab17fc3bc86031bc642bc55283730a5a0f544a4847f0832179c80a82b9078a376c24b84a101ce1f5c582c5ed155d25262c288df120225244824aa98b0a243a553c58512152a962c28864953b0ca477b43d180ea0f4254bc07b02f52a1658f807b192516d62d985b5014d297e2d9844f1b4d28c66118da693f33c5c17f49ad89d638da19fc32b067d154e2528552929304b46da47158e2a133233ec4e70cf9021e1a58e630602021c1c448eb8bfe0c041554817a16e18d2186c30d185e2522186ca5f102e18f466d830c9113437405348179552205c1868aa71292336c1238329166618fc7c88223154a2a7466385eb03de3c441508d40902f2c1444446b9854e239a186c30d14bd13262ff84c8861b2c14669830d0c7a15ac35c863d0ad6222451889ad153a27e447581af054e1b3c789812d01ce31b454b46b9960a222466f8a31102e2a344fc8a97193e11f419b812d09be1ae2264c335166d0c366698b05061a2aa454e8c9519a10e361c68632861b337c5828a3111122aa454b812d135a2a145538949061a088c15b8cca861b0af4546847d0bda205c31f86071cf60c343a480e7066a0cdc38b849313f213242ee8de709be0e3266fc63f08fe31b484484e71e7514be2fe852f0bcd336e6e6894899a32aa44448a9d151a33440d785ed19af172c6784cd389722c1425084b31d8233465548a5f11122a7430581af20cd332e2d88eb307b5331e55489ad21c627e265ec5fd0b6218ea65cc4b303a1326e09b8618992731b42498483200d2c7e63684930932120c24083d1193600fc58f4c4b8c6e3cfc31a4b05a0c22c1431e8d8119252c165828948867f03cc31f81c509660cfc0bf4b0599260cac67580f3150a01ec425817d0256312a211c13f1b222c145858422996b10646c84cab9ec22e040f78ca981ce323a649cc93162625224e7c35b139d327e2fb838d1ec9326e58683d0992f10641b94c939d8231745548a9d192632562528a8c992703cc5188aa914be26b415e860b1e2a1d4c0f786eb150a2524647cde51ece2c42646c5b1180d321e12285a6861f0cc41874013a066095c009863698f334c41354a9f953e12945474c4b98962aa263ad0f90531317631f8176885b179414c4177a07a11b407984b3038a1264290851d007e10b46e7817698972a745468db5152d310e1a386410c423f1c31a4c27989e051c1648fa0984b06bc72e4c1f983a37222a9c4e10aa5305e050809505660d22187c07b04e10c3615e86070e921d4c36886eb061e0c341b2812d04720a841e388889823304c1b94bff8bba408c4f58d7a96170ca45854bed848e3de40464b45879e2d1424b4bdda05a33ba18ccbdd0632422a5eec4190c6216925dec7f71dd6178420c808b1b32136a5d6c5970a852e164de9083004d2dbe60e85e696db139c5a5838d165d2cce2d89068965f139c6f94b2b86ae16e431a4b278b622c9a594c4190fee136c604848702892c8e1a58eae9643139c6ea4b1fa08a05fa58ec05f004e2ff47f54b1b81863bf258cc0e71cf52c5e1e182ae962b1294621417782f238840bb474185761d02589c63d18152c46198807b04e51f8e31f87e2961f09341914b0d80863f02585c24710320c842f1861f0c4e3722584cda31ee237b2583c5e70636428a582c4ed1bad2b5e2d085a7052e428a56ac5b10c2d2b461e48e8a8bf7)) (q (ReplayFast.packedGroup 6 0xabc1e1866d8cda165a6f5c2b70b6217f41b98b2f1c5d26f64de83c31c1a385419685470bc214a429583d31bd6277270ac9bd07860abc4ac49dd896e27724dec9bd185e383263bcc770e7926f64ac8ecd0c06165c50c8958844b0ca4123822489bb1064735808b048a009c4de84dd0fee038471f42a984f60d8c1544d63848a24946b185b3083d00fe877803f041938466c08ecc9c1b0dfc336837f1b3f3b3415786031b3d31e6716821718f138162ae8c13101927e64fc8e489c0738b47dd4e018aee3b342a04dfd9b1213548024df9848a08926f9cf2b086d288630e84b316a907b60f685e684ab288412a4def80c6017c049809d21f937ae0318bf083db07b45fe4de98b6241c26f1c35d193d3776283846306b62cda336c5fd0b6219b45184dd5986a051a6e5c5b90b6e029a6a2c5fd0b622c9c31a90cb1a890d36320834d20b937262d88dc5852643626dfc1af08ba12a42824a578816358a336d071101a1634149866c943328642cc48458b1a28623c7c78f055d1b3e0d786ce807b211401e42218442295c3264da99d9a0abc6cfc3c30b2d32965908ca516d9367657d88a3035e29ea5d6c5e11759366605181449b2f15dc6bc8540980f18fc2d890d9164e1f8c1208c069b1b118c2194d258bfe34926c2c4530c6535ce2d385a10b72381a603c4eb06bd081660382050c6928861278c4d014202942dc8a2089df0f1442a413989de04e26acc5b70b41354e877803b04192b7e2f685eb15bd33c6847842e994b17746ce908885bb15e450d42bf857e0cdc16e43238646303c1194c45808600ec0834c0f863a06841914bf7988a303c2d04bf5a0223b1a37ec52d0dfa381c2d34bf39e8e10d210ec533043a2ea25f8d0ed04d52fbe5fb8a8a87bb0f747218c45014a07aa5edc023083a424a5d4c4170b4d140e4b9904f18390fde22e850284572ea41fb822a978b3114721880c975308ac1f783f317e12d4e2248476845708ac1f583f117e929fe6118e0f1019295e14982d920e12876248911517f916a66118f990b5128365068bda9433308c2ae880c87eb0a5c12742318b4616940328c1c84572fcc1fa8bee845308c4114822b176d08c65e28231175128068598a01196528361158bea8ac3158414c4a018ac20e8a4f9c0b3036d27966b28e0f1ec916fe14885be90f70f3c07b8854902344541e48cf08e271c4c303403d9d1244541e490391e3e00f44f08ff900fa026406084251891154e31f85530c3d1e8e1aa87a288db03cc2364553877a35621c5c23119490dfe1c5837f102227941c589f302ca21ec50c81af0a82023c1e48555141a07bc25285531cde41ac50949e5871628020b2c38b140220440b2893090230e2c50e416f82de01f423585208aab4454744855519a91d6666489e4892b36147ac4165879203cc6cd8e69207221540b2438b8716125404785ef0a82181c15d8e7b01ce1d2435f8f6103de3a244ac4495871625ca211c06300be2d4a1c5c495011e0e2c15d85ef0a8235dc2508e7b1ade399a1c5c423092a29e42f785410c0e1d1c36387490da2023c15d8e7b01ce438c0f785d911421d64259905509320f2c408830d15c2295c253838a9023179419490351aa51d662f785410c0e1d443948af90fda204224ac4950bde299c2a086070e921afc0478b8101ce438c0f782bb08461d1c36386d109661e6482a8499158e0f3c44788271aa62aec3ac8a3a892b2b1c2f78a670a82181c3a486bf011e2e0407390e303de108c24a85ef0a82181c3a88729111e2b0453f8811835e418c7884495896e0f0c24a8546884717bc2a088110c0e1d243a986bf0dd6108c655808e884735cc4088ac70bde150430387530dd61d24368833101e633f404790e303de3d6c5608ab3151228ec22e8423162a2aea408c81114ce03cc53c8d8b9d120f247fc8d8583f22782556c1ef21c5172629285c895070cdc6354a7f94fe12a42538aac94ff29fc2528a8295b712a42538ada9b073c6c84784c09b03180c2cb4d7d8b2e411a6bdd1831de618da19fc33f18b935d60798329206a35d43544ad9866e1b740a88dd28fdb1fb47bd8ad89aef44547fc8b1f219d35d61638243064630d41194d739ae618740bbc32b02ed1fb6253830c88db0714198817f00ea379423684b30fd935ce0e280f3096605e46f68120876b0ed42a34d7188fe40646eb4d5397fa17946a98243040e3cb44f14d6f83de039c7444d6d96222c6c1874d6b81ee03bc312499f8416267a6adce69205240126acc4670eca1874217913f1dbd354e5fe82431c9535461948cea9a970f7c693c3a1092126b631f89ac85b717ac16d43a588a20e920dac0bb03691ec650287b09553177c5544bed86522fb266dc63f19b528162948d268d5b016450242f185e21ab26a4c4811fc9089611285a286fb0b141be4d3581724582005c1890015191e1148646836b06240da4d339a6a3e9a66ecfa51f612b2e2ee842c955317946999088938f12342f3470d86b20d5c70246458e1a2cda0e5c0f3039515062a08aa88b9317f44e345bd8bfa16f22a0c5c919fa150225ec4bd0c8917262e485410aee377455445bd8b7a15d2322c64519b9172e32281cf1a5517262bc85cb0b92339c56545cb8b92382c2a045c992e6172461785cb15f229e44508ae1094a056a6a1c5ed0bde282269fc3bd086d34f65fe8517896e) (ReplayFast.packedGroup 6 0x35ae5c3841e9ac70a3c4f14d539aca383c3194537858a14da1adc35b0a930f242a44d41969a0b5269dc2a7116d34ce29587a30ec9347e1218348963709c458d82729a2738b480d831c99df12441dd86a899d307e41e78e728a5714ac0fb85468f4717847808bfc836318fc66d87a303610a36259828d17fa0eec2484ce381e60f248104cdfa11e42cc642842e899f133c2784cd78832424a669c555009d327e23f8c9e87f30ea41fc4ccb879239ca64fcf751f2d326e2938e6a98ff33bc1be45398a720df2064c1db019112f623f8527198e299c5a2900e839f0ee41e6900e810f336c0e78087097931e61948f9298e30ac4760859917711c8e39184fe85570cb41554c6792e6255429690cd0b62001473584f097e72fcc2374c07825a2742586caa509e21ea207bc0f7161a125a277c0f709dd2fc620b8d9a97b70b046e04bbd85822ea41948f8706aa205a5d6ce4b09212ea616083551b812e160a88ce896f70b0c2ff8c7f13252b6e22e8b149293091444742f98c02403c80e82f90432252254fcadb153d2dbe12190c488a7297c665444b99b617fc6ee43c581e60cc47ce844b1eee0f141d985e109062ff42298df8868701d41a14b49814a0f6a58fca19076e105c12f84348783334c842407780ee0f02219c245061d0ad620b802682f701ec1988d6d061e2c446f2817b048209146c480d5056a10cc5bd8436911f3fcc4474179880a15d2075c13b01d605e2165c1e10b0e0b2c5c34b1d97fa2dba56ec1111b09070e0e188ec958b3acc2d1824d004d2afe0788fe088a708a4803825f0b4e168c2299022955f07f41c24a219b9643a2446c4191a75208686b82930ce11c3625b8b1f0a2d01e61948247041a01e40398a1900be3b7466e8c0f0e1a372c20985a48d5f083456e80791db90c8e1268322863310640468bed0bc20c62156c04f055a0f5444686af157e0e1453281af155e17b425282ed20ca3c42156c2ad009e0e14532888d0d5e2afc4ff85ef035e2abc2528cd6855b013c1c28a65111a1abc55f89ff06fe06bc6e98337055a28e2357cac5009e2b1c02785ff07aa18fc4468821163a1abc6758955155e2ae419485ed08fa28e4303812d0e921c5c5a48a20958b013c1c2837f055a013c1c28a6513720dfc4ff8b850966180c66f8c1115892e1667585ef0c7e181c3a0874901ce1b4482a87990bc22ffc2d3895504720ca45fd8a3886770b1c19d4b31878a12622d6c5ad0aa12c7666d85ff1b9618cc6f384e9193d0ab6156895495bb37046388d40955314b480a46af8d5e2aa46634aa19666301a542c75109523a6a16ec3d505b90cee29a833a94cf11fc5ed4a1d87922872298cee91e990d262988348874b17841d24a198a662ea228fc0990a3d070671d81c0938f0cc454249bd80762c724c9c34b1a3d223e3af8b8486330c645de46db85861b6a109c18304250e166178384885b091c3518ee0870b013c4aa42fb8b621f8a156c24721de00fc6a980150032215411485e31baa2062114c08d1326107a0e1c24717da440454e8453193505962c288b68053070c014414ba1f22e1a027c04f06b60e146f787390a4a151c0b28aa1143205941ad8525070a151c0278def19fe0d241dd8f01202a403c30089c702960cc44de8021055a401c12d848904322a84114414b82ca0d6c29283850a8e013c6f787390c022a8470082fb1432182c0a5861d14cd052e1c2835b0a4a151c780804f1bde05941dd900f137a2a841568cff0042052c80a848904320d2430089c7111e10b47568229845223ea216c27316362cc217dc35b0a4a0e142a38165009e37bc78083bb202a1ce430082b708590ab6292854707763c0417d82ac9543149478083bb137a358c67f49bd9c6a11fc80a483186563e421adc83119fa0d6a418c35b10620cc471c8c85137920c6708895888af30cc469436f8c7e302c19f421f98f2087a14bc5ed0bd620c20d8c5ff05820d546f38d13102e040c14b81b086b7367c550835b0a8e14ac29488270d523d621adc36f1b3e2564700860b02ca17fc0278603079e0f0c1dd8457104e403c533861d17e23be456e8489203a0d6c60a4add8bfe2eb456e44578bfe0b041aa83291a6627e4701845686df367c30184b306de256441383bb07860f3c6be828c95bb179c671849294cf1d4c37587510e522b045338c67111d2a86027895914320f0c2a38def0bc214ac29489dc94332acc2538a888cc32b7455044658b4227ac31d439184320bfa1c2ca1912b10df62f08d6b092d013e02783c3096e0dbe80f8490809f0594232804e8687005407b9006855b0d2467f404f809e28640b2837d0a4a0d0c15685471b5a0cb413880630a4a151c3008f0107760bec8078ef906dd0d0e1be8525009e28640b28603068640c41a48e3119fe39ca1bec04f14320594320834b0bfe398c14890b685f7090c17d404f82ca013c1a58e631c1a0e2473a855f05ea400c089810b09250d261618390868718041608343165a3d743308b0921b5013e8308e0d143205941a48641069617fc73187a9154a205c1c283890536306c02782f72006151c5a2837c9c1b0c040b24385839e0c041c4436f86de0e1417b4a199b3e3b3430182af07862862155c34b0bfe0aaa072cedd20122ff4013848f01c934c67808d30937b151c6b58f5882cb26f47068165185e2562706c6031d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a404b8ba31afe195459d80bf00de01c45e08b0716ee2efc5e7843b10e510c60c38185179604261788b7280870f840218ee3024d036e0ab80da81bb1a945c4404387c2010c77181288087002c04a80dd021203040498043201e0ecc1dd830c87c3025404b80991b66031c59d42f789863ad45e740c3818219a470b8b3b017e315a005c00b179a031c59d806d17a202fc5e08099072e0f6c1ff84428017030c5e980c7167602f45d0806d17a213ec05f8bc1001603041d48ba30cb61c242e38df917b22f3c1cf8c231ace1574204427d88762f3a06dc0db16b1084e19a83631a6a0e243ff40c3801601b45e8809907c22f5c0618b3b017e03ee2e78bc08187026400583e117ae3b8c0368bd10a5e2f040618ba104fa170c5ec80fb0c563f4207dcbcd00da2f440338bd70016030405480950ace15b42988bcf086210ec22f84f3186631042d88631098613442a082f717122ad45b58a03042603ec5b94531886e27aa297c00b00da2f4404c844307c310142b08d64801701b45e8809917aa002c27c84f517422f4c0618bc10a5e10142b083e08a5f01b45e884438b9e2f5a189c48f179909f638280c10caa19a2005cbd5001609f45e78313167602fc2218bc086272f540368bd1087a03040548d61018219a213ec06d17a210f4060852f0e0a1c0c32a86fb04fa2f0405f8669167509f613e80c106261a7c5eb431397b201b45e8831322fa2f32297c0c100da2f44054845e801701b45e88bd5018e2cec05f80bd1782002c2e385cf08862f645eb8bcf062637e45e6400b974201b45e880c10152000638287010caa002c000804c888701b45e885c70b9e2f6436f8bd6818f00ac06080a90e6d03060368bd101320f940608bd307ce32fc5e640c1813203046d78bcc818301b41f58bd0815f171c5e0406d815e2f640638bc101822cec03686f10d0200ac054804d07ca383a06dc14f02a62e2406a8ea2818b18c45e540af8a5e2f4c0628bd521362f340638bc101822cec04c809508020f6c06d8c230726130c5e7844308221bfc33380ae818b03145d0818901822cec22280c7178209f484d8da5179914be0608b3b018a2e8484d8bcd00560fbc335806d8ca6197c0608b3b005602a403644878c9a3eda1fcc45d07f104f603d879d027a106473589250b4a17842f185db0482422c5188df504e505f60be82391e6110ce15e860b06da3c544bb87528543333435e8cc1057a0cc41878b1104720a841888719025606b454b413d827a121c84543c7996a047a1dcc33104e609ac03a894886f707bc700428b8bf218520ffc1ff0b7e2eaa0e2cc0b038a37941988a9701aa0184617807b05160c3c1e38e1919c20dec2988c80851714bc0e28de506622a5c06a843300c201ec1458e1907720dec6cd8b8706363c746fb428b838a37941988a9701aa10cc0308c2f16220a2c7d986250a8e0ee4013824314090a2e588828b0662071454b8de501aa14bc2198c2f027e37f460a452f838a37941988a9701aa01842ee85df0bb63c0c41787b10a8e18341df852e9463401469684d6940b3384640482f905e07146f28331152e0354219806100f638641dc837b1b36281478e8c80940b07146f28331152e03540308e19140a18340fb882f0bb63c0c2ef85dd047e04dc03b852f8a5e165a417c5db1e06177c0e28de506622a5c06a8061185e01ec18783c703ee38646708d5b06f636246b18c80838b071441780ef086728c42938f0321e23864219802694630ee45f8482f838a43c46c541c5905e07147198ad0905f30bc0e28e33146235b403d83310a7e3864821882e946301ec1dc837b186e366a515c37f14fa288c19b8a5a93ef04fc585485990b22c0a4bbc1ef0dd632a242cc97710b22bfc5668b1f0aa9273e23f8cd68d472fb43518b7e80ef3cac03b8d5a934f12cc590465d8472295c266455f8166327211dc55f0536388a035c395047619740354225879a08924a2c3270582444447548e79a163c3a314c5ed0d710f361e682af1f6508963128d050c5100fe2938ee9048e0abc112808b007d1cfe292858b0bf23e6c5a4873e8b7f34442df46b9934e251435c8c2f14b910b6774842c8d732a4454689cf151e1ae454985eb0af2181c3a486bf128a165c76681ef21c633244fb8ba914551ae635c88e7128a273c547863d1b9a28ac3a6856b13ed273e4e785b11521273e5188a909343179c12187a282c326840b0848108fe18f46ea8fe318fa15ac5a4835e82c326840b089ce988b34ec4a049cf8c7a37546e68c66934317942ee8fe91ba6311a1c8c5e50bba0e420b0c9a1097212042ee85e11f9e162c7cd84830bca12640b08cce9343213c3c8c58b18c9148615b8cdb139e029a0b8c4af0c7e0ef463984670a42154c6ef861f020e179428c89a1188a10bc0b88333017a35341308bfd074a04bc3c84e1983f207dc0134e178166014a66ec4a51e91070e1948641068e070c2164c359032178c0464b1f83ee2c7c3548d8a90af0ca418c852710ae091c7818a1919ba3b7440c8c3518023fba63acc7507b538562578dde9c23025c04a835e9c1f15747074e0d83de380e66a804e9bf310ec3a24317862e37da6eec6ed1d692e8e018804d21be02cc5d14dd58336067479943a3874634a2285c50b20f613626e9c5f90aba3f7c14c4d858b6228c2688c0a51a2135f61498ed704d9) (q (ReplayFast.packedGroup 6 0xd42035c02f16e600d42b1827501e6368c78b800b0056042c5d08467045e2cec055805717aa147426b81890c3a3d4c65b824b088a0c743138bd8805f001c5e6802b17a603cc01a84f3001601ac01180d701b203545c4802f006203145e880c701b6194432b86770d3a15ec456814517aa119c287822f174215f459d40c78892100c61440c580d6001c5e68109087e364c5ec402f81b2035c0118007179a00ac5e983e507ce0fb4017406b800e2f340158bd307de03e4035802b024d01ae0038bcd005603cc01a800b018a2f54288819d0a1e2f440358109167610fc7c5822f17b235344698bad137903160628b8900562f4c01a84f30936040445640c5800e00ac0628ddb032d03160628bd500562f4c24d8007179a00d42798ba10152195c38884aa818b001c01580f3189e1242054c0310cd5001e003909b17a1001e0038b3b00d700ac5e983f319d9001e0158bd301e6002c117862d08562f445e7843b016e0fcc03587050e06195437d804d000e1032035c0f30c5a2f44005822f00562f4c01a84f3016e0fcc070405388562f3c21d83e507fe2f5c05b80e10e0a1c0432a86f900a609d40548ffa805f2f445eb8449185100ae18980c5006a00bc59d802b015613cc0638bd10a2a141c5d08bd5031205645e78441072a01ac5c4815313e606d437f86670dc106d61b08bcf01e61044261823303422f2c1b18c991781054e01586990cbe1b82035c15300d505660ac8c22818f056406340c5805e2cec06283e519d9031606281b517a210ec10941b5806a03cc0178b3b005613cc28a85070a2610045d08bd5031235a46e681531712308c6ab80d507420a7a017c00b006a03cc7c5822f036a2e9c017824f17a2145428384291d0e2e845ea8bcf04ce09840598189088201745e08bbf04ee0e2a127c035001603cc117845b095e123c20741b5806a002c0798f8b04d206d47438bd517a210f4109c109062506d62848d4c82b312bc01a4109806a13cc86f8d070e890386215827d08bd036e028866918ae2eec1328b3a8003062405d87050e0e000432a869d0cd2014c85489f316760a8c5d38265178102a666c8bba806b039c01a8bd101b62f4c054810916e60fcc05b80e1072e06d407981271356221c0d6814509561c3c38886770cae15ec33490a91df605620a2c49b028906d60708397006a2f4406d8bd3015213d40a2cd5d17a9038601a8bd101b62f4c0548bcd1bb6038486f865b0e1237e4062410981b62f4c01a8bd107e6036c5e9803517a202a40a28bd509ea03cc6118108828b357c6ed8c3082132f3c5ea8dd9152a3c5c83e40a981b62f4c01a8bd1015204245e68ddb21be196c38480e11bf22f3c847855d17b210fc3a2410987fe02a606d8035081203cc5eb80db006a2f4400583bd091a0ecc6d68b3b01520f94334865b0e1202c43bc851717a6002c1eb85af02122f5421e84f508bd04265fa819d014e0d340e840e189f613d45d08c3b17a9036e25b803517a2123c5e680c787d600c486f86530dde0eac1ca80c598462f3a061c3eb018300c405ed0df072a396a01ac00b017a11c40608bcd01862f3c1ca80bd00160f94079822f167600d41d586f30cb619a2061c0bd0016111c23a40c1817a002c2c840bd817a3fb40608bcd1bb6355c1f28031018a042c5d0866b0186194a062c03117a62dcc09384e3032e2f545c4849b0af619e4061c6ef076103067f683bd1aad02f6005840116a502a6886806d8b862f62023c11316e5010e21f843d17b2384c5ea400b818e2cec05f8bc100862f541f08ba1031201b45e884f9008e10f400580c1015202540618bbf017a097c7278e170552194432b8bcb0d3a0c5c0db8b89054a2322061c18909f210f435088730d3a19540db82a71c2d02f60638b3b017e2f040218bd507c22e840c4806d17a213e421e800b0bc6177c2f280a9012e07a41278b07062a2e245e580590e75011e0218dd7008e053c0368bd100862f5421e800b012a0384452814517960c6c0ca8bbf01862cec05f80bd17822e8435084f906c61a744f940c38016011c0a780e1012a051418d88a517961ad40218bd5032a01b45e8804317aa10f40548e80808f011c59d80c11dd9027e38f84e4808f01b45e8804317aa10f400580c1015202fc05e8bc1174213e404f82f117960e241b1827b036a1a5c10980470a36201a04fc06d17a2010c5ea80bd174213e405f8bc1018202a404c8b7305d61a6c32a8ba30186171c5e68d870aba2f62021c00b018201b45e880a907c22e842188043179a2e8c01886510ca6195c341865f0d3a0bdc5c4809f1dde415c0d98b3b09e602fc6198bc109860d8c0998bcb01a2042204fc043179a030403683e11746195c34e800b174210c45e880a901b62cec05f8bc1013e30cc27985c7036e2f641b180c4813f0f840058043179a03040368ba30ca21bb45e884c31d6a2f3c1cf809f1bb50bde0218bcd018201b41f08ba30ca21bb4221800b17a2025407081471db20bda06dc043179a030403683e11746194437684431742002c5e8809502a6036c5c48bcf01c2051c2618eb48887110c5c4814f00862f3400583e1174210c4060806d17a202a45d180311afe194432b905716761a0c34e80bf03662f04279836318662f2c26182f1026603445b94443829e010c5e6800b07c22e8421885e30bbe1794060806d17a2) (ReplayFast.packedGroup 6 0x152c5b98035001202ba01ac0b717b200045e7805d177e0a0c69c8721211900265ec845517aa2dcc0c9800716b200b400a8ba1006a2f2c14480090eaa2cea01ac0a506ed00ce0038b59005a02dc06c4015806a2f4400a85c117b100560238bcd192a005401a8bd109f202ec0008bcf0882001c5ac83e500662f3401b83950e3500ce1f2803500662cec00a8bd109f206240008bcf00ba001c5ac800b0086014c022404780022f3c00a803517a213e40174045829e36b201ac0350802001c5ac909b179a00dc00a8001179e01145c480cf02a2131402380e8808b02cc025806916e613cc0228001179e0054220818909be01742af814f1e2e135c2428d5680d300d4025851309e6001c5ac909b179a00dc000800b019a0e74681814f1676355c011801907420a7c6e6807c8097002c5a9403597a600045e7805d21362f3400a84410312011401a40479d1a094a022c275002a011402583e5000e2d6400584010892100c5e98bd7204a1de45b98047014d012e84d8007206e355a023c001179e067c83e804a808b30ac32b8cad0d36021413a800716b2426c5e68037002a0624005804d11020f94224847709e606dc1b082a31b122f02021c02d0cd63314778403587de02cc64580a8802b00540d680070251005600a8bd48067001c5ac8157008900ae3bc800b0b9e170c5e0888917b100560008bcf00163b8c5e68395002a2f4405d802b07ca3992015c45507b60e840038ee3092d005622a85071a0100060038b590066010c5d080011676055c8c780448003010c5d0802b17aa062400a842917a200ac01a814f002a10a45e88043174200ac5ea84f9087a02ec128800108bd00ae0218ba10066001c5ac8c2300560f94202908f17121a942618671186d00d60218ba101762f5402384f9036500560218ba1006a2f340038b59001602ac5e880bb00d2028c21c845117aa011c0c484f90366053c0a8807f1712005486f81470ca2130c04f406980d2010c5d0800716b209446098b7709860372034c043174202ac5e880bb00162f540c484f9008e06cc0a7807f0032107c01a800710a9011e01a8bcd0d36195486f40438066002c0348b3b0086111c21480d6808700d45e6803300ca002c5e880b721be19443418047089e0e7c611840517ae044c5b98043014e044451f818103362f545c48e2b179610f446482890d6a0ce45ec859f026a130c212404380ca00cc5e8844f184610140898b73006a2f3486f865501422f4405b800b00d62f2c0c8806d008634748af8bbe80db2f5c07d8bd080d72f5c5e8829d00d9011e0038b59019a011a034c251000e00d45ac806b171205545e6803700d101ae03580aba31e00ca035c03302262dcc0718bd50326001c5ac8057006a2f3401b800b17a20114058814f087a113c6118a3f07ca101413a8c8b01b500d60708033806600d45ea4033800e00cc59d8f8113d6001c24940679b96307a01ac06717a2102c05b803480cf019c0038c6c80cf00cc59d8429182500ce0038b5900ce00cc0558ba1015a055c0808bd500d62e240628b73073a13cc06540c589a6034c839406b81562e840808bd5000e2d640ab804517a6031c0d380c50cea01aa062c69b018902ae20580ab17aa001c07c8b8903ce01140a79073024903e60038b5902aa094407c4101881602ae055803597a62f3c0038b59005a00d45e883f309ea10f406ccd610099012e0038b590332067c06e8ba0806b2f4c0058447006a11d4223800716b200b40058429084e2cec5e683ef009a01a4328814f02ae055436c867717422e248128a3f1dea2dcc13a836106e2368c5e58309032a0cf201ac007006a109c24c403589e6111c26f8bd300ca001c5ac802d0016036402586510cae19dc388902516e604045e683ef095a3d4c609839f1966423c2618bd70a5a0f546f68b89006a1a142da81bf17410406005810081b3002c06c810187f615ca06cc4f317a6001c5ac802d179a0fbc02686570e2212b41cf8cb30b0a2f5a022c10101b2001c5ac8109019e2e240668b731dda01140308bd107ca0fcc1cb8bd307be37b424486a681b303640038b59021203345b980cf171204045e880671dda0f941f9839717a60f7c1ed8ded0226180468b8d1116120cc40bf410997a202c40038ca716b104065e88d7f179903e60038b59006601a2070c3fd1845036672783e881af145423a40d3a2560532035c00716b205440678dff00d503160058cb1088e001c5ac8687026203145e08d1d051e0bca062c00716b2033c0c186870266130c0058cb101a602e406281b317960a5406b8bd3073e100461b8dfb0a5a0de206bc4f3088e13dc2788bd481a70a4414e8bc1018a2f2a063c1ad000e128409140c581723482035ce93179900d626c83e3196617742ba402fa1be341c6fc402b9846423c89684050ce1001e01a802b005e2dcc003810b1d31001e0038bcd005603cc224806b092217742f28481053232cc1f2803101b501ae224806b07b6001c0158d2680d7194c3778007179a0f94018806b07260eb2035c40317ae1de401580350c36119c0178b7301a6001c079806b0bca177c2f1858717761514156891080d7002c079803508ce08bc59d80ab08062f5c3bc86570d3a19543288449005e2dcc279810b174215f45c48f171b46158c13a80c517aa01ac11684d5179d03166f68d670c02))) (q (q (ReplayFast.packedGroup 6 0x15546c584a103de40ba06ccccf0b16413439f40d7929e071454540d39daa051a066c4b918d9031619683470859030648f8c2f014326dc017c9d3011e00bc4ea891f0a4a3c0c2fe87c70b62031449280271ffa362a017c54b005e274c4db80c107920282060c0cd1336231415380c10616260a066c9d3136e247c3e380cc819f071442b40cd838a215c047402f93a60f0c4e9802f13b2247c295808f008607e425b8a1d136d0306060899a818f18f42fb8bbc805f3f3c4e940078b6217f4003802e818b16c475940c388fe21543ce82e302d2422a060c74d001502f62938019079e3c0469182af1c0e35cc052841e8177105426e40b7989e43aa01bc037007d02d66ed8f8910a9002e526800b01623f3c52940b1816a02c44c740b5816a02dc52940b5931e0f5405a8a37148217b430387490d7e0b540f78555149902d6073800b0bb228da058c0b111b902b65b0861316c9002e52680b714a6002c024c1ef19a5002e51788dd016e294c2c480b5001602b452785eb0c0a1d3c35580bd009208dc104898f0e8e1c2c3a486bf059e0b542ea85d70bd60b5c3f88a4118de02ec2bf40bd9272237461782a7145102ee24f844503264472056c0b714a628bc46e8589016a182c3a486bf131e02dc5298a4d0a4a380c0f787f305aa039c51b8d8b1271002e05b8a53145e23742c480b5149a279c2f786050e921afc056800b149d02b605680b7816e396451440b786c2293431e8a37079212e424c80f31aee0ccc30f40b5949a128449c8d77146d02b64c780ad11b9002e292800b1c0502c630180ad149e279c2928585015f2ab470140ad949a294c2c089e70a9629445568d9e801707bc7b0898e8013269c5a584e70c7e1e6405681c902c6422426d85dd00122b7400540ad89ce1e6485e867d0c7e02b40578645194a177428540af89ce2d2c31f8141015e177426b9089016214645aa8caf06ae18e46e5839a816304643cc40af8f3204645b640ad89ce1e6431f8cdb1eaa37846eb40ab892212642f2848106461aa2054c3c31b2d027e1e1809e81431d6c047409f8b1a35e2042c58b051501fe33d81fc80db40b4697406b980601b42748da10b2a3e54035406d8c8617dc28e850f0c8901ae275850f180614ec035850d02420ccc020852b143a0a34049847280d717dc2ab8b6b1e4901a61bf808f1456330c52d4061a056150a029c2c113f1014629485468097320c67a8ece808f0d147284045a1aa0f2488a837c805f19041a68b270bfa00ba021c735009d00de293808d03ee07e4879841d004d00d678f807d1e8a0222019c5ed0792365c58a8cdd08b6102c624403184160002017c5251bd2432c8518e070d6e2b2a015c32d0f6e23aa00ac33100f605f418740118bd61c4c2a8400f92ea00540178599001e31144a0836b0dc61b9435f874b0c0e174c2f6801101ce0b444e140118bb22552007c02f0b320f942c9854b0056311400a897503fa0ac40198035060e00dc018866b0ca2194c65086ef001e2dc4174810d05ce2e945ab8bb3050a085400889d70085003e1f2866b0ca61bbc328867701fa003c1ff83af176900c6018804387fe2ed201bc0b307ca00dc2a5855d0aca191c5e4403787ca152c32384030aca17045e140358a9607f45d880b30c8e15940004033835a128416b83070252039c3a08920805f00ac622801512ea0ac45f28941060e00bc01988b703fa2f9401a8b75177207cc5d582e1043202cc16b84a1006e0134328867719462e740308b2312a900de30083e507e62a9c5f4403585d22eaa019c015188a25d44a0836b0dca1d2c30385ed12b900be017836b0dca1d2c30385eb12e100be0d68be503fa2ee425080b3005e04845ba80e7030a00cc10382e51c5a2f9c5ef8281116e24840eb89710bd61cf473d874f06a6175439785ac80672eac5e3890d1d2217ac324402f85ae0ba41738bc7187e2f9a015cc4512ea00540fe82b10c161d4c375802b12823a941b5802f0b262f945f583070236045416b8b5f16ea1d0c33c8c2b1976195c4408bab124238b40f8898717bd00be6228015056200bc5f28be3096e1662017c54b188a25d400a860b0ea61bac015894106d61d3c32582b1060e0b5c017859917d6046c08a8b5f16ea1d0c33c867f0cbe32441088bc712aa25cc7478b41006617445f485ab0852369a019c57101bd00be7528335096e213c4aa85d916460ef4248810d072100ae62281fd056231c425b8bb6802b05944ba400b837600262738b2f053a2cda003c6411db5000600483e5000e2d64016802f179a0fec5e880b7009a196c3848001179e10ec1ff8bd700162f4c00a8ba108be13d45ea819d005500be00483e5000e2d640168015174200045e780bd17a2100c01786530cd2014406d8b3b0702315a017c00716b200045e78395001200b41f28d46801700241f28001179e10041fe8bd101822f32004c03500662f440178009179a00545d0800b07de34345e9403580662f4401783db0032001c5ac8015174200d48008669016a2cec5e0838105fa3db201ac001179e00245e68395000e2d640168e5a806700045e7800901862f32017c009179a00045e7844908aa2f445ea83eb21be00bc35c865109c23772004c39721360f6c5e8843908aa2f540048bd307e613d40194009872e0f6c7cc8c85002a2e84089845517aa426c5e88bd90872) (ReplayFast.packedGroup 6 0x1b5c6e6822c82bb084406580130072033431e805900ba0574415847d099a1c7436b8ee71b9a002a0aec05900ba36e40d7868d0d26316c3748fc50995033602c805d00ae1f0c3df80c10f8206bc23e8714802700e431e85f70196003402a805900ba015c2588dcd071a137c066871d09961dac3e187ef1dce084c36a80e70d2605740d68012819b00e431e8dcd0196003410880590d2a1b5c11680cd1dce1b7460187b8819b016402b876302ba057c0d680e70025032e06580cd007218f46e687ba819700e40b6816b00b2015c06581670d85032e0658b8082db00e431e80cd1b9a15ac3ea416b819a00e400687630c7a3732066c00d02d61d8410980e7019a00e20b5c03902d6002406080cb042505ae0b5805900ae36e46db868d19823b9c01c863d0ad61ee20b5c039001a084402c80570ece1efc77386d502cf1a4c0af80cb81ce033205fc1ef18c500e63da885b007202fc3468cc104321ff418c8828817f00e41088813001a1dcc02c805702be36e40738799109100e600687730422204c02c8057108200e40ae8db9109206b40af80e70c7e004a01cc05900ba1a3462d821480271dbc259902120aa18b4606851d189e1ab2006c00d0f6a0034414800d038a2142006c21102ee3c2c589805500b2016c2fb863d03423da4009800d1e663d942a780bf172e032c708803916f2196402c805b0cc62e5427c87aa81970d7403840bf8b3e0812038c055014e0b5c02c805b0cb22e3c6d980bf05ce0b94365400d80260684589863d0bee016402d80cb001a317c0b3807106062e3a0b3c05b00b22e4432c859b02e62f745bc8b8d06c61e7a038c14b0cb244fc7dc861f085605d424b400d80b2016c0098b130342032c32c8167001a2e543188b9903523da42fb805509e205ac1d38071014e0a3c2e38b8c82d70e9402c805b0bce05ac16f8b8e82d743e414385f5211d059e0d08b13019618c42d1852d211d032e7b4863d0bee08142cf8c5f0352133c8504013834218f42fb8b13002608142cf8f6518be083c8504013834205b431e85f70c3e05ac0b380cb0466004a0b6c63d02da187a0d0c22703d206848248fdc83d3089c589863d0bee016402e805b1726081414a81eb00ba016402d8b931626089c62681e9191a18f40cb4227962608dc31e85f700b2017402d8c5f04962e4c5cf8c05040a0fd42ce8b8b03ba05cc5ee8b8316fa2e6c11383630f01092e7998dcf1fb908de31e85f700ba015c02d8b3f0d5a081411b8f3318be373c2ce8ad6846f18f42fb805700ba016c59f82050d5a313485081e9041e43341d1423380ae016c1818b3c845f206412382c906420d64033422d8fce3b9c3df422b8dba1ee20bbcf290c8605da10ac2150999086677387d0842b11f441a421390463b9a108ce59185e1ed2104c24717da189c2d242018bc2120c23f8481036e08a4088802683e336d40f88bf883e72fec7c78a830e6507c6095840b1869079e19883b91a32223a040c08110a9075e6dc876082cb059406041cd912229a40d78ac28393301c4ca41bf99f209ca0dec2d5011d06de0128535036d06ee03181a6836f09140d341b59ee608020d9c0650569069e2d1872b0b4d067e16780c08163028466480b0833b2dbc08f419b96022b3c0e2897883330a4c76b826a832f17dc1d141958a5a157460985a0808f342c0234193990a08aa00dc01b2121064625183f683131084849417d894205f40bf8189094e19ec0c881fd030225620c8c141070a172c1864189894206240a08ae0831305fc0c4832d02fa12840fe81811565062e68581bc831333ac0be41819aee338c01a417f830220cc0c0817d06fe17fc250838d02fe2acc7f68d5c83070734235876e8303129c250817f03020c320bfc17d0aa605fa0c0ca891aee25320bfcac7104e044c4ac40359fda00f41e480f51bb600d20bec4a10a8205f40738181094a05fc0f7814115f106062508ae1156635dc4b0417f894a17b46a080c082fb05f40bf8ac082fb12a425286b9071e05f20bfc4a11bbe19820becae1094a2be20b7c483090238640a041698bfe0ca47c983551f223d540d184570c690596666800a82c715746ae8f6482b33324005415781ce042a0aac45d094613f200dc02100362c8a0a9c5f918f505465c284fe829b174c0a4c3d50c0d051e2f78c510e963d841bd8606828b31443a582cf0ba62d1a0a0c523009d04fe25d8fcc826b07bc07381339d12013a094c52721a90206195847f1b221f3409f812907323ee4585808082632c6c819412990960f1a093c1a70241031632080c4806f43c401b412585b2121a091c5ed19b904567688d7c82270f0c699411186620d0a075c32b01d504360c590a4821744546c54109a22a2b42002c5b300090406613814881fb140c4aa40fb807605ba07cc5dd08c903a68278df281c7381433840e18a56125206cc44d0a3d01ae03580db1f2a0c341e488e480d70c34035855511c901ae43080db0f0607bc45e80e10bee0c3407180d901d223a407c8c47097e14fc47288af11de33ac067826900d610da07cc30501b503a607188cb1ec21afc37186c30e520aec06d80e9060a2382074c1af0d820dac19a8f3309be173428040e38606036a070c0db183212e406dc0db11c9037e5998cf51bd1037635c82bd0bda0f246c58d971631036e4788783061a22f44578ce71aee)) (q (ReplayFast.packedGroup 6 0x17640274097928a25b449b8aa5012e305c5864097831a05243a486bf199207bc027804300223c8c260402f80fa26a44da809713a2230c0178fd710dd00be4cc82a7013600bc0c7863f168e1d4c375836b035a34aa04dc1af1cba1b943a5873d13963c6c4e640978c8230b448e4087954a1ea418080870556305c278407d80fa0c3454088150792251c7fc87a30972124203ec07d1f9e272a03ec4b51cc23f3c31e883d120a29c44b38ab9054e302c87d861f112a039c1948a4702e23dac38c40719f8624fa02ec04f079a2044701405b8a860ed42cb405981362d4202bcaf7114e296c82c8ae480ab13b48738638807303047fb819e8047320c6d881888027082c49940119e0e013a006c347065e19040e182471dc22a7403783210346372a001c013001a000c3a48011029217b44164013804600e400680030e9200440a485eb0c4614b42f480551bd20dcc12280130b1a1b6c78d806114be17246b54013801a000c3a48011029218a401c800d00061d240098011029217ac31185b10bda1b8c02b87e3066a31ac3c34057801a0044001874907aa182c25481490bda20aa011c00d00061d24008805d0291004600187490072003400880230bde181c2bb85790c4614b402b8e0100c2037a02bc00d0046000c3a485ef0c0e15e4311801100722ccc3d740238ef6003400187490e7a188c0088039166643043cb401180061d2400680110faa17bc5a3877c8023000c3a486c90072003400980110bde3e3c30382070aee19c42bc86228023000c3a4800d0022032c30340118f72016c02c8c6303de003470087de8007015c01c8023175200e400881ef00ae008c106803f00060034301805500e20ab44fb8075017e06dc303860909422ccc1e0822280e301e401c40238da2004c02c802300e208ac3dd4071804600440f780030da2003477387d50bde181c70081468047000c368800d029217b43e08ee70fd50046001800d002200e402b86bf00e2008c3dc816b02bd008e35f80230072015c001800d0bde3d8430385770f92149c01b904d0451008e03e802300e2015c35f803900aa215c0af407d804601c401c80570d7e3ba40af407180ae2ea401c402380060034008c0110da21afc009805900461b7477387b8802300440a4405780ae1eba02ec5ed0f49015e01c800d0a4e380c0f780030d7e00343c98f61059e05343cb40238f763d843ea40118da21afc02c805b0ba60c4416787ba8007004401180030e2e1a3c01c801306c200346a880a103ae27dc3e081f10f85008e00880030da200e4009800d00aa016402d87bb0dba0c443dc82b90bfe051c2938e031e02179c0fb8bfc80231e4c001c6d11dce000c3cd801100061b4401c802303de051c1e482ae80471b4477386bf05aa039c0ae81468023000c3688ee70fd1000e06987a101a6000c00883c903f9004635f800303de0b5407382cf0bae034c42a87a70e2e016402e84cc800700e435f800307960abc797802308321c5c00840238d7e0f2c7978717086a00ec42a801180b20174266883a8007015435f816d0072000c01280231fda3acc20b83b7163a10bc2b6840119bd000e35f80d302e6000c74487ae800701540b6800300aa00e412686a880070aec2ea800d0072015400180570022196406a8c1d004e380c0ba40578072015402c805d00b62e4c2d380d51839004601c8055082610ac15787df0022009c07780d500fa3224192809700e1000e15d85d500aa3a240018057085627840bac0110fbd015e02e805b175e0b345ad400380ae016c59c82cd0005004600683d500720154010833b0a6a0d2456282070c4616ac008417381a6004c00686bf06c2180c16880e71d12003a0b6c5e505720b440738d4903ca3b72069c0130ea61bac35f803900aa091c0b68a190d5e00e41948319002605ac12381ef05aa0b3c07382b910323704607833506ce06b46f280d282db00e435f881f02d700fc0f782d5059e039c15c810b024f00dc11a403980721d243688127109a00e43a4868f00261ecc1948ceb108e36e43b881c5104905a61608f9110620c9430e8c4f04b1059e29285ff014a086c2de858d053102fe0b3800c8027003400980bf02cf17bc065c5ed0fb502fe00680cb168e181c3c58583015201aa009c00d07aa032c05f801321a6181c2f5862280270f54009415f8fbe3d843e441478f923b9c3fa40cb817e032c617814682bb042c3f44147828e1eca099c1ef0265051e00687af0f2e149c70187490d7e07bc7b08792827f001c6cf40cb819602fa093c08f1dce1fe2065c0cb185e1e4a065c7490da23b9c4a28c2f0f3502fe3cf80cb0e921b4405f822d1752203a066c7a31be1032e00680bf07aa181c2f68802817f1efc3cf87d9001a0dfc02a8809017e051c369822d10ae200205fc00d00b2016c77481c50fce02fc0274039801a1504009c17d0c150036006821100261e7a006c0130eee003400980390f5636e434986e9184900e601c86430026015425f85f70f5e0e3409f80851ac90036006875d002700e4006805d019618f400980cd0ed61db43b0876917f21c7436b8ee71b9a1d8a066c039002618f40658211019a057441b88051b7206bc348868d0d26314466086e91dce1fbc0b487dd17020d9c073833509723ccc7ec8fe31836049a0aec211002600e431e805d02ba201c4018bf90e3a) (ReplayFast.packedGroup 6 0x177c3208327068e30e46cf8db111ce016202ac5ff02fa176c0138e0d00a900ae31b84590c69009e830802700fe02542e5834b00462c34180802b0315025603f80bf0e92416c048c2ad03de1afc4dc8cc9147101fe61780910c82008c013905b012a01fc6a28d09185e180c85685d90c0e039c3a48f4b1241030e87189fe80ff009c2e5807f055902566178972804f30bc82d80950c06088c0618d090c0e1d2435f802712423d0c073868a804f030c04a86410fda370c0138973043a0f72061c0950c8217fc6a94095985e02541a3909f0fae25ca04ac6410bfa18d42d88c2d12e5008e6178022804f0ab40f781588047008c830809509be416c0048aaf004e030c07385d91a860c34366896e804f418482d8023155e10542ff834b1cc638d423f8b7b02060c0459186a903ca009c17c8536820711fc2ff8c970b72273c3378103058a0bfa061cd4301863d0c36287530c0e18242a084a11119030e6a180c10d9a023c18683bd0185025682d86410292057409c80951652008c0a4815d02be04e455781c7012a1d7c197861900de06fc0f3413982be1d7c3209053216218e42ee81391b95057e20d8dc706e9057601186410292416c0ae8637069e2ca41568c2f070505766178149004617743fb809082b326e473389fe829330bc011897281df03bc48c4119800a165a02ac08f1cce24c2011ce3508fe180c3208eb119a6302482d81490a7e21546ed811b023203b475d8023069e0d2c8908dd70c5e0b2a011c53f10aa30bc23f80090c8201541c488711efa382481d859721ae008a0a4cc2f021219046698c09029211fc6418db1004636646b841498c8230247588c2f000e299c5e2414782b20302069c0d3117504ce0f7855481cb125c81c80e481f30d6c29c8e0281bb07bc66740d3933e25ea065c97f04162712028c3bb00a101060208f9680c3018467a400581ba149430082c10bce001488380df0f45001606e85251c06032c70580dd0a4a180416085e7198e380c1aa816702d233dc6dd903b000a034c2d88cbd113a26ba065c5250c020b042f380cb06aa059c6dd816881bf07dc68f40dd81ba149405f87490d7e380c0f780df02660b5407380f9028e00f207cc0bf0e921afc07c413381ba02fc3a486bf0a4a380c0f78cc9026643c43fd41338a4a380c0fb81ef01ba02fc3a486bf0291037e2928e0303de037405f87490d7e04cc0fb81c502ba43c410080de82bb04cc0e285251c06037405f87490d7e07bc0a6ccc9147505263d180df8a4a180467f80df0bcd04ce09981479c1614947018c230df904ce70580dd017e1d2435f85251c0607bc09983c901be180464f852521aa30dc5008c488267037405f87490d7e149470180f983de03be664893481bf179415c82d3092d03767058d85011d035648d8033193e2472065c5b10a4a0b041aa80f91be102fe0a483d50c1605f42f685d30bd202fc31f80cb21a60bec19a835501a629b452189010c3e31ac32781d481a70bec15b852d001237a40698ceb187a3352069c5b1101a038c1778d6a81970f54305814915be0a5c25085eb0bda257c0b790cf156102fe0a483d50c1605f42f585ed017e2b7c14b8a9f0086257c58f8ab0817f0f54305817d0942180c86985b11c8202fc06590d71646091400740cb960a052205fc3d50c1605f42d8880d013e308a059c1f91e06013a048c1fd0559000e0018090812f330462d812d0cba36f2042ced1033101de3d18cef092501366688854808f011c0268c0314210136023801107ca156c2fb82d7188e16544b38aa115e1011e31e801107ca12fc04289e4805f0a9c461402d9896011a008c02d00ee30bc0268011005e2a040278329084607e40fb8d3c805f00441948c2f038a00bc78d8423019e0dfc2ff83551f2201267168052805f004440a80cf15310046617802f0022012440a80dd1459004601780111502013c0f780b300fa02fc3628753168e182404b8902817f3d843ac407d82921d2435f8cc91469012602480a900fa06ac78d8c10809315040bf860b0e921afc02485d303560b3c0f787388167382c0d54049809202fa03ec6070e921afc02190f103de0b541e180e701c1004603e802f031a3544059801103de063405f90f1022502fe2a086070e921afc6648a48802318fc0218011009e178c2ed852909823f4c61040b3945a036c15e8585168e39ec3a480e70d7e04cc167409b8c7e0dfc2ff8cdb06aa0b0463c8de700a630042b781b0809b00b403b8c2f061a01346a88ab9107a05c2026c30d185e00bc5388ab915a6026c1948ae7107a0bb425287490ea21d4c35f87290dd602cc6558a1106aa2ea47c882c118f2067411f804c81672b9c44a81af1e19026e5738a4715a6129483680e70bb22ae204bc4a511fd00361a3800d0d4501de03e8a9b005a01dc04b8af303ee07e455e84b71439025e58b8af2802b00543278c8e80ef01f457b404d9fce04ec03b402d80fa25b404b809b061200bc4a3893f12ce02fc03888b312a23c6c4b485eb0e7a19243a4875312d61afc37580431cba07bc0c390e303ea0b54142802d01660d043ab804c817f15042bc8d9712d20efc608409b80fa00bc4a3800f013625b4021896a813725b40f78951126e3c6c66488b318ee25a204bc02f00fa251c4b3896d012e026c2a085850af2001c483409b925a438c3a081ef01ce)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc66680e7021623d2066c45d0942128c6d0857711fe06bc61282a70dce1ba432587290ba23f2c28040b795e6292c4b68abd02ae06bc38c82a71211027657380c1024e00fc0058a6f013a283c008896507ca0c2c41c8aed0166149c575409d866e004409c8aed12060a9c04e8d5501ba2ba201fc03f15ce20e44b28ab710ae2baa01fc12701be00fc31e8dcd127d00fe06f801107ca033405b814b0a9600fc2ca8c64807f033405b80df029a06bc09f86bf1ec207bc01f8555157500fe06680b701be05340d7813f0d7e3d840f782af007e0f244a8414d8f8a272c04789b5019e24720a5c14b1396273456a808e829706bc09f86bf1ec207bc0a58af515de00fc2aa895682971e445788b3312cd04fe371872506ce0cd40088f3308ba1dfa05bc0cd016e049c4c089ef141e233461286e30d7e284c0a68a1081bf033405b8127029604fc06f898113de283c61286e314221afc0a6c16b1259037e09f80cd029a049c03f815901be03020acd0c10ea61bac0938159184a26620acc585024e02bc03f414d829604fc09380cd14ea27445768c250dc625b435f816b15e5052e09380b706fe2bda09fc0cd016e049c09f899914ea27bc03f808b811602ba09fc011027e283c50a8149835e050e22e84a908f104fe0088127028604fc03f8af28287274406085ef0b06181c0d7845d150904fe00889090273160c05740cd816e049c4378877019a226c03f886301bf161405740cd816e21dc431889910de049c441863d112a2b5444b809d10d20cd4194842c818f037c06640b7827202dc1858aec816f04e409f8355028606bc05b8af717b625b205bc01108ba17fc1aa82c1024e317c79984df0a021cb4375836b00e231e44f18053018e15a405b414386aa22645ed8868827f0d540938a7317b624fa09cc12702722ea40a1813f14e5050e09c8ba915d504fe093817f002202fc3a8872908ba14140d788988273004405f87510e52049c49f89651b7e21a209bc0050f1d04d649281b2824f3964081c007185e25b2045c583015201aa03fc07f00f2299203fc2d700f229b4442837f0bde267403f8a77094a0bb473b87490ea2039c38b87290bb205440358a7108fe1fdc26f86cc80ff0b5c03c880b004e0dfa010c53500420934163807f01163d3a00bc5350042005c4928ac50665009e2598b230a6a008400b863f135a060c5108dcb004e029a03cc0790a96180c2c980790206152c09383bd096e3fb459241278a96337a081c2ad03de01e408190e3137101e603c857705ae0dfc41090ae80f30b5c1bf85ef0c0e1d24368812721c61d040f782ad026a227c56c8a5500f225c209ac2d706fe438c0f782ad0e82039c2ec8452824f17bc16b86070ea61bac1bf812713b60d941b5833505f61aea093c2a7118d040e2a590ae820311fc08082c1005a0e9c0a1862507a633a2080c83f1ff203bc29486a881df0ca416085ff13423e4206dc59721a90356120902d04dd0056073801480d701ac18685f701aa3a0c30b8ad50b1619cc68a40d581aa01ac18684b9129635dc54340d7897235da06ac06b0a96279205dc1c5009e07e40fb80b30a52405a057d0e3026a1d02035c06b129a0c3403580bb015e27ec05f87490d7e2a2408580e7026606f2057c08f0a82438c3a08d6f151101ae18680d50a4e01ac05d80050b2e02ba06ac0bb00d6149c87880b3816617fc701800503ee165c5fe904d202502be86a894280d7149c035866d21aa27d2035c0af00d602ec86087530dd62a0c2c285271c0607bc871891701ae262a057c0db01760354293858501de02bc4cb40ef800e02ea06bd0f1019e269206ac00713d902ee4d880bb01ae222a022c597008902ee06a830d1556149c05d8aa300122a6c35c847d012e1af466490d1151502ee1868aab0a4e0354184814f1036253c0778a8b1e0602ea077c0ef14c2253c0d7830d01aa2a6c62980e702162a2a06aca3301aa253a077cc2f129d035e06b830c81ab206c1868aab019e2a2a04ec5f318d631a46304095800e180c5d4800e80cb248c48a820b1151018629386031b3e165c030406380c601942d3407f858e2c3a037c32b0052053c00386031dd2091c599805f11da09c47138593215e019e1838be11686000413f81d90cc9017e195805f00de01d4117813b026e019a02cc07b0381015605f87490d7e013c0f780ee80971c5c436898d136641644da4041829a023a01cc2b70c7e1dd466d80090a42118c0398dab1b1900b606781268053001c1bf4027849208c2011c641185a25d2003cc2f004e00a42aa8007004e00a48308055007a01042458034800f009c01480550c0643c400380231cc616e43c78e23132617940e78041092d008e01c8263068e01540118641005a310a01cc027027e009c2938007005201fc02a81ef0c0643542cb8a0b0bb2039c2e58b4d00720b5406a402980aa009c0118641009e00a402589590a4e35cc5ff814b03c20954691404b804e00141a58aa50052013c02a80230c82016440b80bd00950166731834b013a0a6c6418d1b0bca3dcc80740298c8201541318059023e2cac1a38621004600a461982b280b3009c02780550c820d1c31a862122060c9c0118603020230e42dd81df0bca0b2400382031af2320c4ee859680ab009c2fe80551b3e01642ed908f1ae501fe2bb85fb1a1d016601380550bfa) (ReplayFast.packedGroup 6 0x2b8a063c72902aa2bea05cc97510a62ccc02f8ba90386216408a8a1f060e00c448840b780be0832055c0ef0a7a441c2ff80ef06aa0df40294089a20e0404077408786520b040fb824318aa2cb410f40838f460392040d1070582031a00cc4b10031007e1cb83ff02c500662fb86430102054c6948025003e006469e40819b42383c7b284e9197e2b2c248406382320422022c077000a0112019c0090021008601087ad0bca18f463e81968043176407380631fae00840408089015600cc7fb8a07010602a473d40338102018c0448fd70bb2008407380330107001c0414033811217c400880ab010e020405480af006624aa055c0890bb2039c0318fd7004217c40088081018202ac041837f1e36088401983070002032c46040ab800e022604389270112021c4ba4089877a3f5c2ec80f5010e02242058021096e12442f0847b01ce018c2f88011006a33544b181ef10d60b5435e8c5b012e2fe400540878be200440108fd700c6176407383bd209e1c342958c2f0102020c4518d9d13be314c52c408380fe350c4f48a171412261425287bc80c70ef43b285e100c500ee198897480433f5c009401785da31640f840138be2004404083bd002e004c0038029209e00846e680cf1666082403f82dd0816285c0918a0880430ef404080130052413c01d861d00421c3201dc081002600a425b83bd092217742f28b2b007610d407483590c6a18dc2cf8c4f064900ee1de8491090617846ef904f0076020c56285b119e1005e1de84af1c2a33ac31f8107065203ea009c5f1077a021c82784b701562c8c1938329002e16c44ba88590102088418388b900260002043c5f1077a12dc2ec84911fda00d42f28d7512e9018e2a98063004d02061de84b70bb203b42488fed01ea17742f085e50102018c58e80871a7e10bc20980b719ee167c12281e31e0e33c42fa90d3001d02de04083bd010e435c67840878bb203b41de84b709221784040806301ea17742f28b1d1f3a11a40438f8b0852321a043c0870102176407680f5077a12dc24885e100c617742f28b1d03ba08c40ed846108d2372c0828de305fd021e04083bd086a11a42ec80ed096e12442f0806301ea17742f28b1d14d63c1c0438249048a078c7958c17020a003c1818558810f2c7411881ed042e04bc0438d891a4a09b4181800e81030ef47ce80810bb203d45358c370111020604083bd096e3e7401a8b01096e397a040c4b7077a3fb453585d9092217946ba80e700220f5405f87490d7e30dc217845b08ce059458a808f199a291201acd77006901de003800306fe01dc040853d17ee297c65f4081800e000c1bf8d7900fb211453f40778006013c2038d810a91000e003800314da001c00189f10bde01ac03b8a77095218243a786f700fe03cc79e801110aa0ea47c64077800e000c4f8807f067e001c00189f108da01fa001c00706fe01ac00189850fc201dc31f8a09094e39f43a486bf125e302c6e68cf303de009c156407780062614035892f142e12a403b806f0b0627a421989fe80ef285c0a488788007001c03f85ef029e01dc03e83370fda18245a782bf1e6a1d243a38753030a1b4436386eb212a3e3c1b280d104f208f405c86b10d6632b4344810d01fe000c24e407d80ee001c03f806b0fda03cc2f786090ea61bac3a486bf00fe01f449d8991195628e203ec06f010225bc4ae80110b062b6a03bc00706de01fa01bc319006d01c60928dc4805f0eec1e7900e802300441f28071005e01dc785802f01e601c425c89c712cd01de038802f1f2a0f24589895080e302dc03b802f00fa071402781030662108c038837f00220f94059853d06f902de0388af080fb25ac038c07700e201f405b88cd118604e400840b780ee01f40388103019a27bc86087490d7e040c03b802f127e0714774804f03de02da066c0770b0a01f4038802f00ba07bc06685ef21c607d448e82070416071407189cc819b00bc49681c513f901f60388103120a003c508807721821d4c37587470d8e1d2436885ef020629c403e8a4705b607ca03ec02f00de01da038c02f020601c403b80bf0ea61bac3a486bf00fa29c448289cb054e0d9419a8bdb148e33240f78015157101f601780711dd201f205bc10313323324513407d805e07144da8077009e07bc05f87490d7e0b3c2e9807c80e301dc05f87530dd61d2435f810300e2003c49f88b31cba0d9419a8951016e00bc0d6891d21e20b3c66482b9126e0cac18e824d157e03ac0fd8224816f07bc09b407780ee2af204ec33f023d01de03b8af2802b00541504077805e07144b64047804a0934691402f808e01dc421802f15ee009c55e4077805e027405b8077222a3fe43d187ce80ef02dc15681f7005e20742598076816f25440178127016e0ccc67540b7805e445425981811646360c7f68527049a16a204ec83d005e2ae40138af0808f011c017403f9c0205047a08e88805f027401f8127005e289c0938011016e29d4538893f01ae298a05bc127133212a42c1836d14e224fc073810b14c500be04e80b710de2704008845d094600bc0ad40b7807e027405b887f057a0044066889b0952160c1b68f1501ce07bc1568e891129033601f809d016e004444a80cd15aa2262066c63d0bee0f946a940b7835e004422e8143016e03340ad8505054e1c9435f88db120a)) (q (ReplayFast.packedGroup 6 0x380c0318c8319ea327c0d34003802e001c301800f0002002c002802900c621ec05e4001802e001c00580050052180c03b8037000213bc05e800e800300dc3018007060e01dc00b80030052003c293804301520f0c11081ef190633d40008065016a069a00bc005000e00a41988423002e01dc01b83c4802f00141988029000e108c6058027007e005c44985e10a6614d47c181b502f60f440984017800a0cc401480450016005c07880750222035402c81c0808b00140138029000e0cc4211803f001603cc4e340178052001400383310846009c01f80030c06165c2ff8c0b002e03cc0228d4f0192179403d811d1bc90116198806d043e2eac12d8130807f180c29380b2804f00141988029000e108c01083c480170014014800b175201ba005c00b000a001c3018cfd001d002e0148005000e000c301808700ee003c0308830800b001401480270a4e43c40228603016601da002c029008a009c8788113004e00140148045000602a401f87490d7e05ac005403f817e282c303400b808e0ab40f78027000a000c00b8007028a1b94005803f0d8a1d4c05f8a0b168d002e0058a25184a21f2023c0210006180c2cb80290252009e00180270042337a013c027017e1d2435f8029008a2ea40238004804f001c03f80050006005c01b8a1b055a16040134047855a1f9451c402783de030a002c005017e1d2435f8029008a000c30185ff1752009c87885271c0612f4059803903de012c0898fab028d009e0148005000e26743e580bf0ea61bac00b8e5d1372009c35d4005800600dc1568ed103de005c3018007060e000406982a7137600144be4045800600a400b86030b0a001c00790f10a4e367c01c81ef1b62011405781450dca24f449488670bfe01546128c9f008e254c3988203204101163018003000e003c0148527123200e601080da800b16041058ce50e79000e01480050072000c29685fd0b6220840108dc902f20ffc6ed8194807300e40028053008a0b0405f8749000a00a43ca82c505860ae42f290d706e608e40278a3901221b4435f8311025626e407b8ccd205232e2029c603155e003a022c045000a180c003800e809f097419882ac808b00a400280390a5a18042f380bf0e92331c240807b0452024201cc02108a600a2002c0050071010609a880c807301dc04f8028806f008403b4029805200dc02280070c06003c1988ceb15f100a601b804515f200dc3018007001e05f402680290bfe150400b863f0012336c04d8ac70042187c2cc8039014a03642748d8f005500e600480410072336c31f80a7070e0a4414d85ab009e074c2258a0c809f09a40ff4041813201cc23581d2806f00a4027805303de01740028041005200dc002804f00a607bc02280bf0e921afc003860300f202c2020c029017e1d2435f81b100810176031802880a7180c04182ac809f0114014808b00a6017402784071c6a03e2045c2c106aa3dbc18f813b18fe03bc04e405383de02fc3a486bf18ba051a022c029017e1d2435f8603008a014c0028063009e07bc020807983ee0b047b783290112344c0554053808a001c00b8a790052014c05f87530dd639740d690f5158d014e4508029017e1d4c3758c25000e29e2022c0070c06003c01bc02900c6256200bc017011600dc03b8063116100de00b80211161005e045804500f2014c01b8011002e02840298045010f2ea403b4053811601141948603012a01dc16091090102021c68985ff06aa02ec0448052812b008447d408b91f201140108003012a243a022c04511f2011400388e30172022c46f80790c060084035800309520f54219800e817301e402288650116237c279800711c601fc0d788d1017e1d243a886bf0e5233240f782ad004201ac3f68f36808b022c03c8045017203040358077017e1d243a886bf0e5200fc42f80071e722352060c0b90116011403c8021078602a4027860b03de1d243a88e6f016a1afc38b87290022332442f815111b102e603c84a9094a01ac050c02111e5011667e8045009e07bc0458077017e1d2435f8cc911ad011630180210089022e46388bf0042018c03b40838042332a03cc0790116020c031c0210c06018a041c8bf01060ab40f7808b00f202fc3a486bf05aa039c47b878520aa12cc0b788b08117242c3c688f9004e243a041c08b066233ac041408b867e020e45a8789121601e406080bf0e921afc0e2804f03de07dc0fc814705aa039c041403f999207bc01f804e80f3001c05c8079222e022c0898076811701e4050808b119d02e603c88ab011622a203cc6031216234400788e31fea01e203dc47f090217840dd820080db09ac036827080b3106c6ac404d966a37ba01dc4d7002100be6eb8010804700bc67d4015959200544298027160100560118afb002a00ec6ce802100d601342518ae2809b0084035803b08ba141439389750dea2c0464b84190632088c1fc804c802b005405c801500222b8c009806b1146008c57d89df14f6214c27084a3018e4144361872d12ea05b41b4824716010056008802315f6296400a88a31b3a00840358ae309461c8c82f401594b200440118afb13be29ec4ba801503de3324361872900f6053c26380f3192637940d680ca8077214c01d861d12ea2c04564813d0b6e16e40798058807700ec30f40b981722c02065c4a109fe) (ReplayFast.packedGroup 5 0x37ac6d44013808e00a402a8ba9166603140248307002e01740188012801b010c23e8005006e00a402a800f025a025c00686bd0fca2c5a002c04700520014198801519d600f4830807b00861384017812b00a206b40e540518052015429380471e0200fc00782bd00a6015c19b804900a240e407380590e31015e1b386c10dd207bc3948b1700821402017c04700aa0cc46758cfd001b00f402b800c800300f401480550a4e011c029814f00062d14617803f0002017c00a82bd00ca014402486cf066e04ac1b386c1005e1ba40f784df0e522c5c02b850080cb000c2938b45004a413469e807c80bf149c013805f011900ae0158d9480c306a46ca405f80223b72028c5ff202500e60288ecd162e36a4554866c801b00e47d74005800a0cac0a78009166602dc5d4824700be42b40428593166a0034033405b8f4601a2002cee90009016601f82a70025013e70c805a8077000c01d404b87de01aa022c3f100d5010622e806a8073128c0354011883a004201ac58f02c500b68788b1e804f43c4016401780e20882007c00f011e001c29380450b6200e2007c06d006a011402c808f009e001c06780270a4e3c0c0078c9b00820184025871d0dae1b7400b85ff00c9012e0228059011e013c00380cf001e326c406840b00c20044266847d009501b66178058801f003c02c8045038a001a034cd31092101967fe810a80c7064c035400180020732030c00103910176000885880b30004493405780022fba02ac0011591014e000910a809f00043e9404b80022722024c0011405011e000895a808b00044df404380022ad201fc00114d100f60008ac2806f000444840358002268a013c0011329005e0008988802b000451e4013800223f2007c00110e90026000800914fa30bc4bc400980020054004800f06aa0b0400589e3000a17fc040804900160024044800f8002023c51182bb00120014453800f15fa06bc5728007002e00442708acf002600f403580e71caa064200bc00115ca00144538afd1d6201ac22e84a302b60a9c489400f8c7e00240008dcd12f10026000836110ba003c00b8afd001207bc4bc8acf0226332a00bc001001e001445381af14b60d840478ae5002e28ac01384df159e00f401080e700d633347298190804f00040478005114e296c0078017066a17fc31d8027005300045674027807a15540848035021e08ec08d82f4802f00040d782bd0d8204cc56740098002296c0478cc90d7a316c00288a700120044096805700d2330c26f84c8801f0004580400b800225e2003c00100290016000819a800711fc00840018052180c0038017000217fc001800f0a4e))) (q (q (ReplayFast.packedGroup 4 0xcc004800d00260042006c0150032046c00f8003001a1242005c00f001500d6007804c800300d4000404598ca000200ec00f0039010e7858000807f00040078160807b3754000403b9fb2000201ccf65000100de63e8000806718f400040318bee0002017c00f03a100b6007835e8057162c000402989720002013c3030001007e00f80290902009a014c001096a0ffc24840278002163c00a86110c1e34a2011c30b0001007e88980008033000400c84b51b42000400c84b507fe126200cc023190a000400c8b67003e008e000801916ce02b40258b628033008c00c8b5d001e344465f40198032008e0228b62803332542e28b68802f3f3c00040159cae0002009c0010c7a17e470780350c6618d41ec8060801b357c0064011990a352a002c0050a2d003e72c80008017095c0158d371b29002600086150bf2018a003c0190003001c00580010aaa00b4004400b808e002c003802100fa04a2006cc230075001625b848117fa1aa4598400180a6015401480470a4e00140008015004e023459990f3058e00440274001801e0014019802900aa149c02380530002000c7808037007230bc0f781f7007e016402d8ff1009217fc0118f82800b003c0098015057a001401b804700520154029804308fa025c00686bd05a2332407381ef01c2) (ReplayFast.packedGroup 3 0x2407384930902006400a8029008213cc237800901ce000c013800b0a9a00bc090400b802a0104279846f0012039c0148027001600f4090400b88de00240738493090617740054013802600840208029000613cc00d849901ce3e2c5f980088037004c010804109e6006c0738b530011006e00a802100520f2400d802709261774022800b0b2a00fc0904013804200a4009400b806635ea001c4f3002a00a46e880030bba03cc0138033008a0074021800a803b005401980270372069400e40138126004c591401981320f6a009c0992299003e07e85a112e50036248801109020002004c01f002a006408d81171d32)) (q (ReplayFast.packedGroup 2 0xea000c023006200147ff800700020112002c005005200340224007808a1654002c031006600dc0018035000a009469440038006011401480110aba001c6af8038800f01140018029002200ac611855d0922126424180f5001d000e0018007002e25ba001c0130006005c4aa4003802613cc014846f0082) (ReplayFast.packedGroup 0 0x40198dcd000500060188023000a000400b8c74800b008c05280a3005a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25490 : (runProg 6 (evenMask 217) (s25490,get4 s25490 0) p25490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h54 h56 h64 h68 h76 h84 h90 h99 h106 h107 h110 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25490 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4427 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5460 u38 38) u53 53),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u99 Z1849 99),(R u121 Z3059 121)⟩,⟨⟨Z296,Z4977,Z296,Z296⟩,⟨(R u7 Z1143 7),(R Z5655 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 (R u106 Z2117 106) 121),Z3430⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R (R Z5159 u50 50) u84 84) u107 107),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5858 u50 50) u53 53),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2478 u46 46) u64 64),Z3689⟩,⟨⟨Z705,(R Z5319 u90 90),Z705,Z705⟩,⟨Z1646,Z7307,Z1646,Z1646⟩,Z2675,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4532 u38 38) u50 50),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5499 u53 53),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z1920,(R u127 Z3242 127)⟩,⟨⟨(R u71 Z330 71),(R (R Z5043 u50 50) u53 53),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5689 u53 53),Z1182,Z1182⟩,Z2242,Z3498⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1497 u125 125),Z6899,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R Z2506 u110 110),Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5348 u53 53) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z7413 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4211 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4643,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1053,(R Z5552 u107 107),Z1053,Z1053⟩,(R u7 Z1992 7),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R (R Z5734 u38 38) u53 53),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u76 Z2288 76),Z3566⟩,⟨⟨Z641,(R (R Z5241 u22 22) u50 50),Z641,Z641⟩,⟨(R Z1579 u63 63),Z6990,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2607 u118 118) u122 122),Z3830⟩,⟨⟨(R u76 Z795 76),(R (R Z5382 u90 90) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1751,(R Z7578 u28 28),Z1751,Z1751⟩,(R u56 (R u54 Z2881 54) 56),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4909 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1110,Z5596,Z1110,Z1110⟩,Z2057,Z3375⟩,⟨⟨(R u65 Z430 65),(R Z5115 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R (R (R Z5803 u50 50) u53 53) u107 107),Z1369,Z1369⟩,Z2402,Z3614⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5281 u22 22) u53 53) u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,(R Z7132 u28 28),Z1606,Z1606⟩,(R u99 Z2647 99),(R Z4059 u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5408 u53 53) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),(R Z7650 u28 28),(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,(R u121 Z2961 121),(R Z4348 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4447 u50 50),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z924,(R (R Z5475 u50 50) u107 107),Z924,Z924⟩,(R Z1870 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z308 7),(R Z4996 u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z5659 u38 38) u53 53),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u106 Z2164 106),Z3446⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5170 u84 84),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1447,Z6886,Z1447,Z1447⟩,Z2486,Z3696⟩,⟨⟨(R u7 Z714 7),(R Z5325 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1653,(R Z7322 u28 28),Z1653,Z1653⟩,Z2686,(R Z4164 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4547 u38 38),Z35,Z35⟩,⟨(R u4 Z973 4),Z5514,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1954,(R u127 Z3247 127)⟩,⟨⟨Z334,(R (R (R Z5057 u22 22) u84 84) u90 90),Z334,Z334⟩,⟨(R Z1203 u22 22),(R Z5696 u50 50),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2259,Z3505⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R (R Z5211 u22 22) u38 38),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1535 126),Z6919,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u121 Z2541 121),Z3762⟩,⟨⟨(R u71 Z751 71),(R Z5355 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,Z7497,Z1712,Z1712⟩,(R Z2771 u125 125),(R Z4224 u22 22)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4667,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1062,(R Z5562 u53 53),Z1062,Z1062⟩,(R u99 (R u71 Z2010 71) 99),Z3333⟩,⟨⟨(R Z386 u68 68),(R (R (R Z5084 u53 53) u84 84) u90 90),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 Z1280 121),(R (R Z5741 u38 38) u50 50),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2318 u46 46) u61 61),Z3574⟩,⟨⟨Z649,(R (R Z5252 u22 22) u50 50),Z649,Z649⟩,⟨Z1585,Z7055,Z1585,Z1585⟩,(R (R Z2612 u118 118) u122 122),Z3859⟩,⟨⟨Z799,(R (R Z5388 u90 90) u107 107),Z799,Z799⟩,⟨(R u106 Z1755 106),Z7587,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u56 (R u54 Z2890 54) 56),(R (R Z4291 u50 50) u90 90)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4929 u22 22),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1119,(R Z5606 u38 38),Z1119,Z1119⟩,Z2069,Z3382⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5131 u84 84),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1375,Z5818,Z1375,Z1375⟩,(R u127 Z2435 127),Z3618⟩,⟨⟨Z683,(R Z5287 u22 22),Z683,Z683⟩,⟨(R (R Z1630 u30 30) u64 64),Z7166,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2652,(R Z4087 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5425 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,Z7725,Z1830,Z1830⟩,Z3018,(R Z4379 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4456 u53 53),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u3 3),(R Z5482 u50 50),(R Z941 u3 3),(R Z941 u3 3)⟩,(R Z1897 u53 53),Z3115⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5010 u38 38),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5676 u53 53) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3454⟩,⟨⟨(R u76 Z578 76),(R (R Z5181 u50 50) u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6890,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2490,Z3729⟩,⟨⟨(R u7 Z722 7),(R (R Z5334 u50 50) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1657,Z7334,Z1657,Z1657⟩,Z2706,(R (R Z4176 u53 53) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4604 u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R Z5526 u50 50),(R u4 Z982 4),(R u4 Z982 4)⟩,(R Z1972 u110 110),(R u127 Z3257 127)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5062 u22 22) u38 38) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5720 u38 38) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u106 Z2280 106),Z3521⟩,⟨⟨Z620,(R (R Z5218 u22 22) u53 53),Z620,Z620⟩,⟨(R u126 Z1546 126),Z6928,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u121 Z2548 121),Z3787⟩,⟨⟨(R Z779 u12 12),(R Z5361 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1738 u38 38) u42 42) u50 50),(R Z7512 u28 28),(R (R (R Z1738 u38 38) u42 42) u50 50),(R (R (R Z1738 u38 38) u42 42) u50 50)⟩,(R u127 Z2862 127),(R Z4235 u22 22)⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),(R Z4687 u50 50),(R (R u4 (R Z165 u3 3) 4) u12 12),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨Z1072,(R Z5568 u53 53),Z1072,Z1072⟩,(R u71 Z2018 71),Z3351⟩,⟨⟨(R u1 Z398 1),(R (R Z5096 u50 50) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5789 u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2334,Z3591⟩,⟨⟨Z653,(R (R Z5260 u22 22) u38 38),Z653,Z653⟩,⟨Z1590,Z7070,Z1590,Z1590⟩,Z2635,Z3863⟩,⟨⟨Z808,(R Z5395 u90 90),Z808,Z808⟩,⟨Z1761,(R Z7592 u28 28),Z1761,Z1761⟩,(R (R u56 Z2903 56) u64 64),(R Z4307 u90 90)⟩⟩,⟨⟨⟨Z288,(R (R Z4946 u50 50) u90 90),Z288,Z288⟩,⟨(R Z1127 u118 118),(R Z5626 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2078,Z3388⟩,⟨⟨(R u76 Z477 76),(R Z5136 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1379,(R (R Z5824 u50 50) u53 53),Z1379,Z1379⟩,(R Z2449 u107 107),Z3635⟩,⟨⟨Z690,(R (R Z5298 u22 22) u50 50),Z690,Z690⟩,⟨Z1635,Z7204,Z1635,Z1635⟩,(R u99 Z2658 99),(R Z4107 u53 53)⟩,⟨⟨Z866,(R Z5437 u50 50),Z866,Z866⟩,⟨(R u4 Z1834 4),Z7810,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z3032 57),Z4395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R Z5490 u53 53),Z958,Z958⟩,Z1905,(R Z3120 u122 122)⟩,⟨⟨(R u71 Z322 71),(R Z5032 u53 53),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),(R Z5683 u53 53),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3470⟩,⟨⟨(R u76 Z585 76),(R (R (R Z5197 u22 22) u38 38) u90 90),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1487,Z6895,Z1487,Z1487⟩,(R Z2501 u110 110),Z3737⟩,⟨⟨(R u71 Z736 71),(R Z5344 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),Z7342,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2718 u84 84) u120 120),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4624,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R (R Z5536 u38 38) u50 50),Z1023,Z1023⟩,Z1977,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u7 Z342 7),(R (R Z5071 u22 22) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1235,(R (R Z5726 u38 38) u50 50),Z1235,Z1235⟩,(R u106 (R u76 Z2284 76) 106),Z3548⟩,⟨⟨Z629,(R Z5228 u22 22),Z629,Z629⟩,⟨Z1564,Z6947,Z1564,Z1564⟩,Z2589,Z3824⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1744,Z7520,Z1744,Z1744⟩,(R u127 Z2866 127),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4704,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5575 u50 50),Z1103,Z1103⟩,(R u71 Z2023 71),Z3357⟩,⟨⟨(R u65 Z422 65),(R (R Z5106 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5796 u50 50) u107 107),Z1358,Z1358⟩,(R (R Z2344 u110 110) u125 125),Z3606⟩,⟨⟨(R Z673 u30 30),(R (R (R Z5264 u22 22) u38 38) u53 53),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u127 Z1595 127),(R Z7097 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u99 Z2642 99),Z3875⟩,⟨⟨(R u1 Z823 1),(R Z5401 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1803 99),(R Z7596 u28 28),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4319⟩⟩,⟨⟨⟨Z292,(R Z4960 u50 50),Z292,Z292⟩,⟨(R u7 Z1135 7),(R (R Z5639 u50 50) u53 53),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2082 u120 120),Z3424⟩,⟨⟨Z493,(R (R (R Z5142 u38 38) u50 50) u84 84),Z493,Z493⟩,⟨Z1390,(R (R Z5839 u50 50) u53 53),Z1390,Z1390⟩,Z2463,Z3661⟩,⟨⟨(R Z701 u110 110),(R (R Z5308 u22 22) u53 53),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1641,Z7295,Z1641,Z1641⟩,(R u56 Z2671 56),(R (R Z4124 u22 22) u84 84)⟩,⟨⟨Z909,(R Z5448 u50 50),Z909,Z909⟩,(R Z1839 u35 35),(R u121 Z3046 121),(R Z4407 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4435 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z5462 u38 38),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u99 Z1850 99),Z3071⟩,⟨⟨(R u7 Z304 7),Z4983,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5656 u38 38),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 (R u106 Z2119 106) 121),Z3441⟩,⟨⟨(R u76 Z522 76),(R Z5165 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5864 u53 53),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2479 u64 64),Z3690⟩,⟨⟨(R u7 Z707 7),(R Z5320 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z7314,Z1649,Z1649⟩,(R u56 Z2683 56),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4535 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5504 u53 53),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z1921,(R u127 Z3243 127)⟩,⟨⟨(R u71 Z331 71),(R Z5045 u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,Z5691,Z1187,Z1187⟩,Z2247,Z3500⟩,⟨⟨(R u76 Z595 76),(R (R Z5203 u22 22) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1498 u125 125),Z6900,(R Z1498 u125 125),(R Z1498 u125 125)⟩,Z2507,Z3758⟩,⟨⟨(R u71 Z746 71),(R Z5350 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z7418,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1054,(R (R Z5553 u50 50) u107 107),Z1054,Z1054⟩,(R u7 Z1993 7),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5080 u84 84) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),(R Z5736 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2295,Z3569⟩,⟨⟨Z644,(R (R Z5247 u22 22) u38 38),Z644,Z644⟩,⟨Z1580,(R Z6999 u28 28),Z1580,Z1580⟩,(R (R Z2608 u118 118) u122 122),Z3833⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5384 u50 50) u90 90) u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u106 Z1752 106),Z7583,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u56 Z2884 56),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4913 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1113,(R Z5600 u38 38),Z1113,Z1113⟩,Z2058,Z3376⟩,⟨⟨(R u65 Z431 65),(R (R Z5121 u50 50) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R (R Z5805 u50 50) u107 107),Z1370,Z1370⟩,Z2412,Z3615⟩,⟨⟨Z679,(R (R Z5283 u22 22) u107 107),Z679,Z679⟩,⟨Z1614,Z7147,Z1614,Z1614⟩,Z2648,Z4067⟩,⟨⟨(R u65 Z849 65),(R (R Z5413 u53 53) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),(R Z7693 u28 28),(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,(R u121 Z2962 121),Z4351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4448 u50 50),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5476 u107 107),Z926,Z926⟩,Z1871,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z314 7),Z5000,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5661 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u106 Z2166 106),Z3449⟩,⟨⟨(R u76 Z573 76),(R (R Z5172 u50 50) u84 84),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1461,Z6887,Z1461,Z1461⟩,Z2487,Z3716⟩,⟨⟨(R u7 Z716 7),(R Z5328 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1654,Z7326,Z1654,Z1654⟩,Z2694,(R (R Z4167 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4595 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R Z5523 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1957,(R u127 Z3254 127)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z5058 u22 22) u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1210,(R Z5703 u53 53),Z1210,Z1210⟩,(R (R Z2264 u12 12) u42 42),Z3512⟩,⟨⟨Z599,(R (R Z5213 u22 22) u107 107),Z599,Z599⟩,⟨(R u126 Z1536 126),Z6920,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u121 Z2542 121),Z3763⟩,⟨⟨Z754,(R Z5356 u90 90),Z754,Z754⟩,⟨(R (R Z1734 u38 38) u42 42),Z7499,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2825,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),(R Z4675 u50 50),(R (R u4 (R Z162 u3 3) 4) u12 12),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z1064,Z5564,Z1064,Z1064⟩,(R u71 Z2012 71),Z3335⟩,⟨⟨Z387,(R Z5090 u84 84),Z387,Z387⟩,⟨(R Z1282 u90 90),(R (R Z5743 u38 38) u53 53),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R Z2319 u46 46) u61 61),Z3575⟩,⟨⟨Z650,(R Z5253 u22 22),Z650,Z650⟩,⟨(R u127 Z1586 127),Z7056,(R u127 Z1586 127),(R u127 Z1586 127)⟩,Z2613,Z3860⟩,⟨⟨Z800,(R (R Z5391 u50 50) u90 90),Z800,Z800⟩,⟨(R u106 Z1756 106),(R Z7588 u28 28),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u56 (R u54 Z2891 54) 56),(R (R Z4292 u50 50) u90 90)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4935 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1124 u118 118),(R Z5617 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2071,Z3384⟩,⟨⟨(R u76 Z467 76),(R (R Z5132 u50 50) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1376,(R Z5819 u53 53),Z1376,Z1376⟩,(R u127 Z2437 127),Z3619⟩,⟨⟨Z684,(R (R Z5288 u22 22) u53 53),Z684,Z684⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7173,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u99 Z2655 99),Z4091⟩,⟨⟨(R u65 Z856 65),(R Z5427 u53 53),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1831 4),Z7728,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u57 Z3020 57),(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u3 3),(R Z5484 u53 53),(R Z942 u3 3),(R Z942 u3 3)⟩,Z1900,Z3117⟩,⟨⟨(R u71 Z318 71),(R Z5027 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5678 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3456⟩,⟨⟨(R u76 Z579 76),(R (R Z5188 u53 53) u84 84),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1475,(R Z6891 u28 28),Z1475,Z1475⟩,Z2497,Z3732⟩,⟨⟨(R u7 Z723 7),(R (R Z5336 u53 53) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z7337,Z1659,Z1659⟩,(R (R Z2714 u84 84) u120 120),(R (R Z4191 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4608 u53 53) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z986 4),Z5530,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R Z1974 u110 110) u118 118),(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z5065 u22 22) u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5721 u38 38) u53 53) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u106 (R u76 Z2281 76) 106),Z3522⟩,⟨⟨Z621,(R Z5220 u22 22),Z621,Z621⟩,⟨(R Z1547 u90 90),Z6934,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u121 Z2550 121),Z3789⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u106 Z1740 106),Z7513,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2863,(R (R Z4239 u22 22) u53 53)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),(R Z4688 u50 50),(R (R u4 (R Z166 u3 3) 4) u12 12),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1073,Z5570,Z1073,Z1073⟩,(R u71 Z2019 71),Z3352⟩,⟨⟨(R u65 Z415 65),(R (R Z5098 u53 53) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5790 u50 50) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2336,Z3593⟩,⟨⟨Z654,(R (R Z5261 u22 22) u38 38),Z654,Z654⟩,⟨Z1591,Z7073,Z1591,Z1591⟩,(R Z2637 u35 35),Z3864⟩,⟨⟨Z811,(R (R Z5397 u50 50) u90 90),Z811,Z811⟩,⟨(R u99 Z1792 99),(R Z7593 u28 28),(R u99 Z1792 99),(R u99 Z1792 99)⟩,(R u57 Z2941 57),(R Z4308 u90 90)⟩⟩,⟨⟨⟨Z289,(R (R Z4948 u53 53) u90 90),Z289,Z289⟩,⟨(R Z1128 u118 118),(R Z5628 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R Z2079 u120 120),Z3390⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R (R Z5139 u38 38) u84 84) u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1381,(R Z5826 u50 50),Z1381,Z1381⟩,Z2454,Z3641⟩,⟨⟨Z692,(R (R (R Z5299 u22 22) u50 50) u53 53),Z692,Z692⟩,⟨Z1637,(R Z7217 u28 28),Z1637,Z1637⟩,(R u99 Z2659 99),Z4115⟩,⟨⟨Z878,(R Z5439 u53 53),Z878,Z878⟩,⟨(R u4 Z1836 4),Z7813,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z3033 57),Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z5494 u50 50),Z961,Z961⟩,Z1911,(R Z3123 u122 122)⟩,⟨⟨(R u71 Z324 71),Z5034,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),Z5685,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2196,Z3471⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1490,Z6896,Z1490,Z1490⟩,(R Z2502 u110 110),Z3739⟩,⟨⟨(R u71 Z739 71),(R Z5345 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),Z7347,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2757,(R Z4199 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4627 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R (R Z5538 u38 38) u53 53),(R Z1044 u22 22),(R Z1044 u22 22)⟩,(R u7 Z1981 7),(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5075 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1239 57),(R (R Z5728 u38 38) u53 53),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2285,Z3550⟩,⟨⟨Z631,(R (R Z5229 u22 22) u50 50),Z631,Z631⟩,⟨Z1574,(R Z6961 u28 28),Z1574,Z1574⟩,Z2590,Z3827⟩,⟨⟨Z788,(R (R Z5368 u38 38) u90 90),Z788,Z788⟩,⟨(R u106 Z1746 106),(R Z7529 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u127 Z2868 127),(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4715 u53 53),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5582 u53 53),Z1105,Z1105⟩,Z2030,Z3359⟩,⟨⟨(R u65 Z424 65),(R Z5107 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),(R Z5797 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2345 u110 110) u125 125),Z3609⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5266 u22 22) u38 38),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z7112,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2644,Z3881⟩,⟨⟨(R u65 Z840 65),(R (R Z5403 u50 50) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z7628,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,(R u121 Z2955 121),(R Z4335 u107 107)⟩⟩,⟨⟨⟨Z293,(R Z4962 u53 53),Z293,Z293⟩,⟨(R u7 Z1137 7),(R Z5641 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2083,Z3425⟩,⟨⟨Z509,(R (R (R Z5144 u38 38) u53 53) u84 84),Z509,Z509⟩,⟨Z1391,(R Z5841 u50 50),Z1391,Z1391⟩,Z2472,Z3663⟩,⟨⟨(R Z702 u110 110),(R Z5314 u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1642,Z7298,Z1642,Z1642⟩,(R u56 Z2672 56),(R Z4131 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5450 u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u99 Z1845 99),(R u121 Z3048 121),(R Z4408 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5473 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u99 Z1852 99),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u7 Z305 7),(R Z4985 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R (R Z5657 u38 38) u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),Z3443⟩,⟨⟨(R u76 Z525 76),(R (R Z5166 u50 50) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1439 76),Z6884,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2480 u46 46) u64 64),Z3691⟩,⟨⟨(R u7 Z710 7),(R (R Z5321 u50 50) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1650,Z7320,Z1650,Z1650⟩,(R u56 Z2684 56),(R (R Z4148 u38 38) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4539 u38 38) u53 53),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z969 u67 67),(R Z5510 u38 38),(R Z969 u67 67),(R Z969 u67 67)⟩,Z1923,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z332 71),Z5049,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R Z5693 u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2248,Z3501⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1499 u125 125),Z6901,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u121 Z2535 121),Z3759⟩,⟨⟨(R u71 Z748 71),(R (R Z5352 u38 38) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z7490,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4655,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,(R (R Z5555 u53 53) u107 107),Z1056,Z1056⟩,(R u7 Z1997 7),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z369 71),(R (R Z5081 u84 84) u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R (R Z5738 u38 38) u50 50),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2310,Z3570⟩,⟨⟨Z646,(R (R Z5249 u22 22) u107 107),Z646,Z646⟩,⟨Z1582,Z7037,Z1582,Z1582⟩,(R Z2610 u122 122),Z3854⟩,⟨⟨(R u76 Z797 76),(R (R Z5385 u90 90) u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1753 106),Z7584,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u56 Z2885 56),(R Z4284 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4915 u50 50) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R (R Z5602 u38 38) u50 50),Z1114,Z1114⟩,Z2061,Z3378⟩,⟨⟨Z436,(R (R Z5127 u38 38) u84 84),Z436,Z436⟩,⟨Z1372,(R (R Z5812 u53 53) u107 107),Z1372,Z1372⟩,(R Z2425 u63 63),Z3616⟩,⟨⟨Z680,(R Z5285 u22 22),Z680,Z680⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7163,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u99 Z2649 99),Z4068⟩,⟨⟨(R u65 Z851 65),Z5423,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z7695 u28 28),Z1818,Z1818⟩,(R u121 Z2963 121),(R Z4356 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4451,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u3 3),(R (R Z5477 u53 53) u107 107),(R Z938 u3 3),(R Z938 u3 3)⟩,(R (R Z1894 u38 38) u53 53),Z3102⟩,⟨⟨(R u7 Z315 7),(R (R Z5006 u38 38) u50 50),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R (R Z5674 u50 50) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u106 Z2171 106),Z3451⟩,⟨⟨(R u76 Z575 76),(R (R Z5178 u50 50) u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6888,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2488,Z3722⟩,⟨⟨(R u7 Z719 7),(R (R Z5329 u38 38) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1655,Z7332,Z1655,Z1655⟩,Z2695,(R (R Z4168 u50 50) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4599 u50 50) u107 107),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z977,Z5524,Z977,Z977⟩,Z1963,(R u127 Z3255 127)⟩,⟨⟨(R u7 Z336 7),(R (R Z5059 u22 22) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R (R Z5718 u38 38) u107 107),Z1222,Z1222⟩,(R (R Z2268 u12 12) u42 42),Z3517⟩,⟨⟨Z609,(R Z5214 u22 22),Z609,Z609⟩,⟨(R u126 Z1541 126),Z6923,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u121 Z2544 121),Z3764⟩,⟨⟨Z758,(R (R Z5357 u50 50) u90 90),Z758,Z758⟩,⟨(R (R Z1735 u38 38) u50 50),Z7500,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R u56 Z2831 56),(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R Z4679 u50 50) u53 53),(R (R u4 (R Z163 u3 3) 4) u12 12),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z1067,(R Z5566 u50 50),Z1067,Z1067⟩,(R u71 Z2013 71),Z3339⟩,⟨⟨(R u1 Z389 1),(R Z5094 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5745 u38 38),Z1296,Z1296⟩,(R (R Z2320 u46 46) u61 61),Z3579⟩,⟨⟨Z651,(R (R Z5254 u22 22) u53 53),Z651,Z651⟩,⟨(R u127 Z1588 127),Z7059,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2620,Z3861⟩,⟨⟨(R u76 Z802 76),(R Z5392 u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1757,(R Z7589 u28 28),Z1757,Z1757⟩,(R u56 (R u54 Z2894 54) 56),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4941 u38 38) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1125 u118 118),(R (R Z5619 u50 50) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2074,Z3385⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R Z5133 u84 84),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨Z1377,Z5821,Z1377,Z1377⟩,(R u127 Z2441 127),Z3620⟩,⟨⟨Z686,(R Z5290 u22 22),Z686,Z686⟩,⟨Z1633,Z7174,Z1633,Z1633⟩,(R u99 Z2656 99),Z4095⟩,⟨⟨Z859,Z5431,Z859,Z859⟩,⟨Z1832,Z7732,Z1832,Z1832⟩,(R u57 Z3021 57),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4484,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u3 3),Z5486,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1902,(R Z3118 u122 122)⟩,⟨⟨(R u71 Z320 71),(R Z5030 u50 50),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),Z5680,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u106 Z2186 106) u122 122),Z3458⟩,⟨⟨(R u76 Z582 76),(R (R Z5193 u22 22) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1484,Z6892,Z1484,Z1484⟩,Z2498,Z3733⟩,⟨⟨(R u7 Z725 7),(R Z5338 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z7338,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4192 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4615 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z989 4),(R Z5534 u38 38),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z1975 u110 110) u118 118),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z5066 u22 22) u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5723 u38 38) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u106 Z2282 106),Z3524⟩,⟨⟨Z625,(R (R Z5224 u22 22) u38 38),Z625,Z625⟩,⟨Z1553,Z6937,Z1553,Z1553⟩,(R u121 Z2551 121),Z3791⟩,⟨⟨Z782,(R (R Z5365 u38 38) u90 90),Z782,Z782⟩,⟨Z1741,Z7514,Z1741,Z1741⟩,Z2864,(R Z4247 u22 22)⟩⟩,⟨⟨⟨Z194,(R Z4695 u53 53),Z194,Z194⟩,⟨Z1074,(R Z5572 u50 50),Z1074,Z1074⟩,(R u99 (R u71 Z2021 71) 99),Z3353⟩,⟨⟨(R u65 Z418 65),(R Z5102 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5791 u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2339,Z3595⟩,⟨⟨Z657,(R (R (R Z5262 u22 22) u38 38) u50 50),Z657,Z657⟩,⟨(R u127 Z1592 127),Z7078,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R Z2638 u35 35),Z3866⟩,⟨⟨(R u1 Z814 1),(R Z5398 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1794 99),(R Z7594 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u57 Z2946 57),Z4315⟩⟩,⟨⟨⟨Z290,(R Z4950 u90 90),Z290,Z290⟩,⟨Z1129,Z5630,Z1129,Z1129⟩,(R Z2080 u120 120),Z3415⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z5140 u38 38) u84 84),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1388,(R Z5828 u53 53),Z1388,Z1388⟩,Z2459,Z3654⟩,⟨⟨Z695,(R (R Z5301 u22 22) u50 50),Z695,Z695⟩,⟨Z1638,Z7246,Z1638,Z1638⟩,Z2661,Z4116⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z5443 u38 38),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R u4 Z1837 4),Z7844,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z3034 57),(R Z4399 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4524 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5495 u50 50) u53 53),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z1914,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z325 71),Z5040,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),(R Z5687 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2210 u35 35),Z3472⟩,⟨⟨(R u76 Z591 76),(R (R Z5200 u22 22) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1495 u125 125),Z6897,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2503 u110 110),Z3741⟩,⟨⟨(R u71 Z740 71),(R (R Z5346 u50 50) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),Z7351,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2758,(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4628 u50 50),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5540 u38 38),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,(R u7 Z1986 7),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z5076 u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),(R Z5730 u38 38),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u76 Z2286 76),Z3563⟩,⟨⟨Z632,(R (R Z5236 u22 22) u38 38),Z632,Z632⟩,⟨(R Z1577 u63 63),(R Z6972 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,Z2596,Z3828⟩,⟨⟨(R u76 Z790 76),(R (R (R Z5369 u38 38) u53 53) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u106 Z1749 106),Z7566,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u127 Z2869 127),(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4716 u53 53),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,(R Z5589 u107 107),Z1107,Z1107⟩,(R u56 Z2047 56),Z3372⟩,⟨⟨(R u65 Z427 65),(R Z5108 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),(R (R Z5798 u53 53) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2346 u110 110) u125 125),Z3611⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z5279 u22 22) u50 50) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1598 127),Z7123,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u99 Z2645 99),(R Z4055 u22 22)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z7632,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2956 121),Z4339⟩⟩,⟨⟨⟨Z294,(R Z4968 u38 38),Z294,Z294⟩,⟨(R u7 Z1139 7),(R Z5648 u53 53),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2095 57),Z3427⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5146 u38 38) u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1392,(R Z5848 u53 53),Z1392,Z1392⟩,(R (R Z2475 u46 46) u64 64),Z3665⟩,⟨⟨(R Z703 u110 110),(R (R Z5316 u38 38) u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,Z7301,Z1643,Z1643⟩,(R u56 Z2673 56),(R Z4135 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5456 u38 38),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u99 Z1846 99),(R u127 (R u121 Z3055 121) 127),Z4415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5474 u107 107),Z917,Z917⟩,Z1861,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4995,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5658 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),Z3445⟩,⟨⟨Z531,(R Z5167 u84 84),Z531,Z531⟩,⟨(R (R Z1442 u84 84) u90 90),Z6885,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2485,Z3692⟩,⟨⟨(R u7 Z713 7),(R (R Z5323 u53 53) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1652,Z7321,Z1652,Z1652⟩,(R u56 Z2685 56),(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4540 u38 38) u53 53),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z971,Z5513,Z971,Z971⟩,Z1951,(R u127 Z3246 127)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5052 u53 53),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u56 Z1200 56),(R (R Z5694 u50 50) u53 53),(R u56 Z1200 56),(R u56 Z1200 56)⟩,Z2250,Z3503⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R (R Z5206 u22 22) u90 90),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 Z1530 126),Z6902,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u121 Z2538 121),Z3760⟩,⟨⟨(R u71 Z749 71),(R (R Z5354 u90 90) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z7491 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2770 u118 118) u125 125),(R Z4223 u22 22)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4659 u53 53),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1058,(R Z5560 u50 50),Z1058,Z1058⟩,(R u71 Z2007 71),Z3326⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2316 u46 46) u61 61),Z3572⟩,⟨⟨Z647,(R Z5250 u22 22),Z647,Z647⟩,⟨(R u127 Z1583 127),Z7038,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2611 u118 118) u122 122),Z3858⟩,⟨⟨Z798,(R (R (R Z5386 u53 53) u90 90) u107 107),Z798,Z798⟩,⟨Z1754,Z7586,Z1754,Z1754⟩,(R u56 Z2888 56),(R Z4288 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z4926 u22 22) u38 38),Z247,Z247⟩,⟨Z1116,(R (R Z5604 u38 38) u53 53),Z1116,Z1116⟩,Z2067,Z3380⟩,⟨⟨Z440,(R (R Z5129 u84 84) u107 107),Z440,Z440⟩,⟨Z1373,(R Z5817 u50 50),Z1373,Z1373⟩,(R u127 Z2430 127),Z3617⟩,⟨⟨Z681,(R (R Z5286 u22 22) u50 50),Z681,Z681⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7165,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u99 Z2651 99),Z4071⟩,⟨⟨(R u65 Z853 65),Z5424,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1829,Z7703,Z1829,Z1829⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4455 u53 53),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u3 3),Z5481,(R Z940 u3 3),(R Z940 u3 3)⟩,(R (R Z1895 u38 38) u53 53),Z3106⟩,⟨⟨(R u7 Z316 7),(R (R Z5008 u38 38) u53 53),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5675 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u106 Z2177 106),Z3452⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5179 u50 50) u53 53) u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6889,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2489,Z3725⟩,⟨⟨(R u7 Z720 7),(R Z5333 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1656,(R Z7333 u28 28),Z1656,Z1656⟩,Z2700,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4603 u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),Z5525,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R Z1971 u110 110) u118 118),(R u127 Z3256 127)⟩,⟨⟨(R u7 Z337 7),(R (R Z5061 u22 22) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5719 u38 38) u50 50) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u106 Z2279 106),Z3519⟩,⟨⟨Z615,(R (R Z5216 u22 22) u50 50),Z615,Z615⟩,⟨(R u126 Z1542 126),Z6926,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u121 Z2547 121),Z3784⟩,⟨⟨Z774,(R (R Z5359 u53 53) u90 90),Z774,Z774⟩,⟨(R (R Z1736 u42 42) u50 50),Z7506,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,(R (R Z2851 u53 53) u63 63),(R (R Z4231 u22 22) u50 50)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4680 u50 50) u53 53),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨Z1070,Z5567,Z1070,Z1070⟩,(R u99 (R u71 Z2016 71) 99),Z3341⟩,⟨⟨(R u1 Z392 1),(R Z5095 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5748 u38 38) u53 53),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,Z2332,Z3589⟩,⟨⟨Z652,(R Z5256 u22 22),Z652,Z652⟩,⟨(R u127 Z1589 127),Z7064,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R Z2634 u35 35),Z3862⟩,⟨⟨(R u76 Z803 76),(R (R Z5393 u53 53) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u106 Z1758 106),(R Z7591 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u56 Z2897 56),(R (R Z4300 u53 53) u90 90)⟩⟩,⟨⟨⟨Z287,(R Z4944 u90 90),Z287,Z287⟩,⟨(R Z1126 u118 118),Z5625,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R Z2077 u120 120),Z3386⟩,⟨⟨(R u106 Z473 106),(R (R Z5134 u53 53) u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1378,(R Z5823 u50 50),Z1378,Z1378⟩,(R u127 Z2443 127),Z3633⟩,⟨⟨Z689,(R (R Z5292 u22 22) u50 50),Z689,Z689⟩,⟨Z1634,Z7176,Z1634,Z1634⟩,Z2657,Z4103⟩,⟨⟨Z864,Z5435,Z864,Z864⟩,⟨(R u4 Z1833 4),Z7808,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z3022 57),Z4391⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4492 u50 50),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R Z5488 u50 50),Z954,Z954⟩,Z1903,(R Z3119 u122 122)⟩,⟨⟨(R u71 Z321 71),Z5031,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),(R Z5681 u50 50),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3469⟩,⟨⟨(R u76 Z584 76),(R (R Z5196 u22 22) u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1485,Z6893,Z1485,Z1485⟩,Z2500,Z3735⟩,⟨⟨(R u71 Z733 71),(R Z5340 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z7340,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R (R Z2717 u84 84) u120 120),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4623,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R Z5535 u38 38),(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R Z1976 u110 110) u118 118),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z5067 u22 22) u50 50) u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5725 u38 38),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u106 (R u76 Z2283 76) 106),Z3547⟩,⟨⟨Z628,(R Z5227 u22 22),Z628,Z628⟩,⟨Z1554,Z6942,Z1554,Z1554⟩,Z2556,Z3823⟩,⟨⟨(R Z783 u12 12),(R (R Z5366 u38 38) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u106 Z1743 106),Z7518,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u127 Z2865 127),(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4703,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R (R Z5573 u50 50) u53 53),Z1075,Z1075⟩,(R u99 (R u71 Z2022 71) 99),Z3355⟩,⟨⟨(R u65 Z421 65),(R (R Z5104 u38 38) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5792 u53 53) u107 107),Z1341,Z1341⟩,(R (R Z2342 u110 110) u125 125),Z3596⟩,⟨⟨Z663,(R (R Z5263 u22 22) u38 38),Z663,Z663⟩,⟨(R u127 Z1594 127),Z7084,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2640,Z3868⟩,⟨⟨(R u1 Z817 1),(R (R Z5399 u53 53) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1797 99),(R Z7595 u28 28),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u57 Z2947 57),Z4316⟩⟩,⟨⟨⟨Z291,Z4958,Z291,Z291⟩,⟨(R u7 Z1132 7),(R Z5632 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2081 u120 120),Z3422⟩,⟨⟨(R u106 Z484 106),(R (R Z5141 u38 38) u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1389,(R Z5833 u53 53),Z1389,Z1389⟩,Z2461,Z3656⟩,⟨⟨(R Z700 u110 110),(R Z5305 u22 22),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1640,Z7294,Z1640,Z1640⟩,Z2666,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨Z897,(R Z5445 u107 107),Z897,Z897⟩,(R u4 Z1838 4),(R u127 (R u121 Z3045 121) 127),Z4403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4531 u38 38) u50 50),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5497 u50 50),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z1919,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5042 u50 50),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1177,Z5688,Z1177,Z1177⟩,(R Z2213 u35 35),Z3489⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5201 u22 22) u90 90),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1496 u125 125),Z6898,(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2504 u110 110),Z3750⟩,⟨⟨(R u71 Z742 71),(R Z5347 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z7364,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,Z2761,(R Z4203 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4631,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R Z5551 u107 107),Z1051,Z1051⟩,(R u7 Z1987 7),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),(R (R Z5732 u38 38) u50 50),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u76 Z2287 76),Z3564⟩,⟨⟨Z635,(R Z5239 u22 22),Z635,Z635⟩,⟨(R Z1578 u63 63),Z6976,(R Z1578 u63 63),(R Z1578 u63 63)⟩,Z2602,Z3829⟩,⟨⟨(R u76 Z791 76),(R (R Z5371 u38 38) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1750,(R Z7568 u28 28),Z1750,Z1750⟩,(R Z2874 u120 120),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4907 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1108,(R Z5592 u50 50),Z1108,Z1108⟩,(R Z2052 u38 38),Z3373⟩,⟨⟨(R u65 Z428 65),(R (R Z5109 u50 50) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R (R Z5802 u50 50) u107 107),Z1368,Z1368⟩,Z2401,Z3613⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5280 u22 22) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,Z7126,Z1600,Z1600⟩,Z2646,(R Z4056 u22 22)⟩,⟨⟨(R u65 Z845 65),(R (R Z5406 u50 50) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z7641,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,(R u121 Z2957 121),(R Z4347 u50 50)⟩⟩,⟨⟨⟨Z295,Z4971,Z295,Z295⟩,⟨(R u7 Z1141 7),(R (R Z5654 u38 38) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 (R u106 Z2115 106) 121),Z3428⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5157 u84 84) u107 107),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1393,(R Z5855 u50 50),Z1393,Z1393⟩,(R (R Z2477 u46 46) u64 64),Z3670⟩,⟨⟨(R Z704 u110 110),(R (R Z5318 u90 90) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1644,Z7303,Z1644,Z1644⟩,Z2674,(R Z4136 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5458 u38 38) u50 50),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u99 Z1847 99),(R u127 (R u121 Z3057 121) 127),Z4423⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25490 ok25490)
