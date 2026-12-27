import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s37843 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277151) (lf 7674755349754201849888) (lf 90117)) (node (lf 11476983971) (lf 7084324427007554584600) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 837769590141796404) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 1103490773108179006) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1663115) (lf 94567060045852) (lf 7674728336952530599984) (lf 1663115)) (node (lf 26941055082509) (lf 119852807553052) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8043681236124437119030) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1044928581433901068) (lf 679987) (lf 679987))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 1035944469373550620) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8486511185782886891584) (lf 1744981) (lf 1744981)) (node (lf 17249067201) (lf 127555698065428) (lf 17249067201) (lf 17249067201))) (node (node (lf 8043618172539877081226) (lf 981894678989979720) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 102816351084699) (lf 1008926169741606952) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451407) (lf 1103490770289606676) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326247) (lf 7674737329858134196246) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1204359) (lf 3342703) (lf 7674638258362913259556) (lf 1204359)) (node (lf 94569074278532) (lf 1143997876691959832) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530236715013) (lf 1144016568389681204) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805189808295) (lf 134706148212846) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 119852807454731) (lf 999907981276201030) (lf 647215)) (node (lf 846773498580123812) (lf 100059182432284) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13960298636) (lf 8412724203990356328502) (lf 13960298636) (lf 13960298636)) (node (lf 2023543) (lf 7231799298206673846292) (lf 2023543) (lf 2023543))) (node (node (lf 954846693886673028) (lf 125351036878859) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 1144050653250650140) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005383) (lf 8486511190180933402696) (lf 14967005383) (lf 14967005383)) (node (lf 3383707) (lf 5903651740395191353366) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 1026915279751774252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 17114587295) (lf 1103473178908606496) (lf 17114587295) (lf 17114587295)) (node (lf 3309873) (lf 7305649328194964455450) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8781442903887011250214) (lf 2483134469)) (node (lf 10847144912192706764834) (lf 7822284261949826400280) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15369543813) (lf 1008922871206674484) (lf 15369543813) (lf 15369543813)) (node (lf 16040878251) (lf 8781316788803793485836) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 100064618266664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 1008906378532012060) (lf 11879702699) (lf 11879702699)) (node (lf 14966989007) (lf 9150485882748046737466) (lf 14966989007) (lf 14966989007)) (node (lf 2023607) (lf 6493974571253223391252) (lf 2023607) (lf 2023607))) (node (node (lf 6715326495144419672198) (lf 981884783653765174) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322647) (lf 109955995041832) (lf 135802505322647) (lf 135802505322647)) (node (lf 1646745) (lf 8486529211176512684116) (lf 1646745) (lf 1646745)) (node (lf 3260687) (lf 7674566193072293806102) (lf 3260687) (lf 3260687))) (node (node (lf 14966841503) (lf 1144039658134208523) (lf 14966841503) (lf 14966841503)) (node (lf 140200551833775) (lf 8043618180232095678508) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859683) (lf 1103503965503078436) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 7674701303260138422298) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899151889) (lf 83571943735320) (lf 1044949473899970598) (lf 4899151889)) (node (lf 1333091880732508196) (lf 8265123213309972791320) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120453701) (lf 1144039658134208564) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718439) (lf 7305604284502109274124) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 125351036780555) (lf 14027071633) (lf 14027071633)) (node (lf 35737416605737) (lf 981890277923356700) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027399313) (lf 8043681241621995257920) (lf 14027399313) (lf 14027399313)) (node (lf 1720444884563640414) (lf 828753600833699860) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 828750302635278484) (lf 1116994970222805003) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116998273120780440) (lf 1008908577555300392) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 9150621011627589025888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7674638250666331865110) (lf 3293467) (lf 3293467))) (node (node (lf 123708011454609) (lf 1143997876691763224) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744825) (lf 9371846803936382615596) (lf 141300197744825) (lf 141300197744825)) (node (lf 1603336999258325028) (lf 134702523875376) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 7674638256163890004000) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3375461) (lf 828753601907441700) (lf 155659)) (node (lf 15235113123) (lf 8412490000317058220056) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 981884780365135924) (lf 13356277955) (lf 13356277955)) (node (lf 135805726957799) (lf 1103496271069052996) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9887652990688889487364) (lf 3489890315) (lf 1044943977012838448) (lf 9887652990688889487364)) (node (lf 1351106279510458380) (lf 139646432772124) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698537163) (lf 9150485880549023481910) (lf 14698537163) (lf 14698537163)) (node (lf 2007251) (lf 855785093665898508) (lf 2007251) (lf 2007251))) (node (node (lf 1220629) (lf 102258474123275) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 1026940568519524380) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 8043735289215570313288) (lf 14295916693) (lf 14295916693)) (node (lf 1157564758855778496) (lf 7674728321559367811092) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15944730714125) (lf 1035937874518523976) (lf 15944730714125) (lf 15944730714125)) (node (lf 846779546229620890) (lf 1026943867054456872) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 12913288357382577569822) (lf 1103469879702585366) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195179) (lf 8191291199919214952470) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3457393) (lf 936849888569327652) (lf 1335435)) (node (lf 1026915284114751620) (lf 8412535036313332006936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565910847266820) (lf 1008911876090232884) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 123154631229468) (lf 999913478834339920) (lf 1302673)) (node (lf 846773498580074636) (lf 116553870114844) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465227) (lf 9371972910223507357750) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 1044917586854330388) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238247673875) (lf 136348770959412) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578646) (lf 864785690750451752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14966907031) (lf 9371972920119112007752) (lf 14966907031) (lf 14966907031)) (node (lf 3260681) (lf 7231817313704694988822) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 1117012563684425818) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405487) (lf 6863008545114027376684) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510338081) (lf 1103490771094913056) (lf 6510338081) (lf 6510338081)) (node (lf 3473717) (lf 7305658335394219212826) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630814725) (lf 3408255) (lf 909828290939273254) (lf 4630814725)) (node (lf 127005338427555) (lf 9150449835259330035736) (lf 127005338427555) (lf 127005338427555)) (node (lf 56629748359235) (lf 1144030862041055284) (lf 56629748359235) (lf 56629748359235)) (node (lf 15973761194) (lf 828744804203675660) (lf 15973761194) (lf 15973761194))) (node (node (lf 3288473613) (lf 102263909990440) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 1144014369366392860) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 8486457139288823463994) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7305631310497920057364) (lf 25233924214) (lf 25233924214))) (node (node (lf 2214797335) (lf 1026920777309929483) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925142) (lf 125351036878888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239449) (lf 9371981933915436531796) (lf 15101239449) (lf 15101239449)) (node (lf 3195157) (lf 7305649325995941199894) (lf 3195157) (lf 3195157))) (node (node (lf 35736342732825) (lf 83565568294936) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588483047582) (lf 9371783753541599313964) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504023779) (lf 1103478676869480486) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 7674737332057157451802) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885655154692) (lf 83572212269080) (lf 127555698245674) (lf 1188989885655154692)) (node (lf 10994520702000933650442) (lf 9150593950447406153752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1477224663142154308) (lf 8043618185729653817398) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 17114718383) (lf 7010483400919983849484) (lf 17114718383) (lf 17114718383))) (node (node (lf 1543675923) (lf 136348770959400) (lf 1543675923) (lf 1543675923)) (node (lf 4362477609) (lf 1116998268757737500) (lf 4362477609) (lf 4362477609)) (node (lf 6107603027) (lf 8043735284817523802176) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887647) (lf 1044926382947483668) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 50031738724379) (lf 900825487650652224) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 1008911876090232872) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122060489244826) (lf 1103473177566429196) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 891813891356016662) (lf 3178785) (lf 3178785))) (node (node (lf 1008911880453079184) (lf 864774695634141208) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557171377) (lf 8486457131592242069548) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474425509) (lf 1103492971191943216) (lf 128108474425509) (lf 128108474425509)) (node (lf 3342663) (lf 891813892027105312) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3539301) (lf 1044926384021225508) (lf 548883)) (node (lf 29140078370853) (lf 864774695634239512) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 1144014369366392884) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 134705745281094) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 11610988677) (lf 102263909990428) (lf 891817192172601406) (lf 11610988677)) (node (lf 97318390292621) (lf 864785690750451740) (lf 97318390292621) (lf 97318390292621)) (node (lf 1794251) (lf 8412670160794827784246) (lf 1794251) (lf 1794251)) (node (lf 2023603) (lf 7674728317161321299980) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 109960223064116) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1026943867054456860) (lf 12550824099) (lf 12550824099)) (node (lf 1728711) (lf 9150539933640156676168) (lf 1728711) (lf 1728711)) (node (lf 3227907) (lf 8191246162823429537812) (lf 3227907) (lf 3227907))) (node (node (lf 2214830101) (lf 981901273039798283) (lf 2214830101) (lf 2214830101)) (node (lf 12953559213) (lf 1144039658134208552) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862863) (lf 1103486372377247766) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391789) (lf 828750302701420570) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1044949473765752868) (lf 1597603)) (node (lf 30239321546787) (lf 7822257240352062128152) (lf 30239321546787) (lf 30239321546787)) (node (lf 15369543875) (lf 954873077803057204) (lf 15369543875) (lf 15369543875)) (node (lf 136904835899593) (lf 828743704692031500) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1433739) (lf 136347495137291) (lf 7674737351848366751806) (lf 1433739)) (node (lf 4228259887) (lf 126450682724380) (lf 4228259887) (lf 4228259887)) (node (lf 5302214727) (lf 8043645209526441345082) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7305604288900155785236) (lf 16712130791) (lf 16712130791))) (node (node (lf 1252030384833749010) (lf 864791193073483830) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 105015777091735) (lf 1008900880973791272) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843413) (lf 8412697198885266473044) (lf 1843413) (lf 1843413)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 1026943867054456843) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117047) (lf 8043600165833586163756) (lf 140200686117047) (lf 140200686117047)) (node (lf 17248821471) (lf 1103512761327796256) (lf 17248821471) (lf 17248821471)) (node (lf 3424567) (lf 7305676349792728727578) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 83571943604235) (lf 1071957877524906022) (lf 11074183301)) (node (lf 1035923583015338118) (lf 8265042148516679974936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1468229558448218178) (lf 1117012562409111604) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1957999) (lf 7674521151578461880332) (lf 1957999) (lf 1957999))) (node (node (lf 663569) (lf 109960491499560) (lf 663569) (lf 663569)) (node (lf 16040452263) (lf 981886979388424220) (lf 16040452263) (lf 16040452263)) (node (lf 1712209) (lf 9371927876426256826426) (lf 1712209) (lf 1712209)) (node (lf 16712016057) (lf 1044923084412551188) (lf 16712016057) (lf 16712016057))) (node (node (lf 10268893333) (lf 864793387331960843) (lf 10268893333) (lf 10268893333)) (node (lf 106115288719513) (lf 837769590141796392) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711950537) (lf 9371954915616207143002) (lf 16711950537) (lf 16711950537)) (node (lf 3227927) (lf 828753600967917590) (lf 3227927) (lf 3227927))) (node (node (lf 87045020344130017658339344) (lf 837753097467166744) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028272) (lf 8265006130714777223212) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892579) (lf 1103490771497566246) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 7674584212968361459744) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 954846693215076376) (lf 891813893100847152) (lf 1138699)) (node (lf 12550774955) (lf 9150620972045170425880) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 7379562420672666271798) (lf 14027399367) (lf 14027399367)) (node (lf 24696963152) (lf 828752500785184780) (lf 24696963152) (lf 24696963152))) (node (node (lf 3422740499) (lf 837764098019508268) (lf 3422740499) (lf 3422740499)) (node (lf 106114751766673) (lf 1008916274136809500) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698586323) (lf 9150539929242110165056) (lf 14698586323) (lf 14698586323)) (node (lf 140204310388927) (lf 7305703368091958116372) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 85232590957989897410068490) (lf 1008911878707740736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834533905444192282) (lf 954873077803057192) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 745557) (lf 1103490769752735756) (lf 745557) (lf 745557)) (node (lf 3195173) (lf 7305766419586253045782) (lf 3195173) (lf 3195173))) (node (node (lf 2617548835) (lf 1008889885857480728) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 8486484153190006341676) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099005867797004452) (lf 134702926594110) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244363) (lf 127555698163744) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1044928583044513828) (lf 1138821)) (node (lf 88253503491431971867082756) (lf 1008889885857579032) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 981886979388424244) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 1103512764146368586) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 109960491499548) (lf 891820490707484740) (lf 647185)) (node (lf 103915728511141) (lf 1008900880973791260) (lf 103915728511141) (lf 103915728511141)) (node (lf 13624713357) (lf 8412697182392592056374) (lf 13624713357) (lf 13624713357)) (node (lf 1108019663920054450) (lf 6051207677487115059220) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 117108257235077) (lf 119852807651339) (lf 117108257235077) (lf 117108257235077)) (node (lf 169328347856932) (lf 1035953265466703900) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826967) (lf 8486484168583169130568) (lf 1826967) (lf 1826967)) (node (lf 3350935) (lf 1044946174157078548) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 1026937269984591883) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 900814488306352172) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070879) (lf 134705744887830) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 6125057707475405668378) (lf 3178801) (lf 3178801)))) (node (node (node (lf 172037) (lf 3449251) (lf 828759099599880230) (lf 172037)) (node (lf 56628540137507) (lf 8486340027006813945880) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377215173) (lf 1035937872303685684) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117020816129425608) (lf 7453151215494289850380) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695879) (lf 94567328481320) (lf 1044943978355015748) (lf 1695879)) (node (lf 7449468971) (lf 864791188308672540) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 7822320309438543102010) (lf 7449731143) (lf 7449731143)) (node (lf 2089207) (lf 1044919785877618708) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 954863185621057590) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 1144008871808172072) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843401) (lf 8412724220483030745172) (lf 1843401) (lf 1843401)) (node (lf 3326221) (lf 828750302432985110) (lf 3326221) (lf 3326221))) (node (node (lf 12819095707) (lf 1117015860944044043) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 9371765739143089799212) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101206689) (lf 1103486373316771876) (lf 15101206689) (lf 15101206689)) (node (lf 3440955) (lf 855785094605422618) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 123154362793995) (lf 7453376409769309945894) (lf 1368199)) (node (lf 26940786663461) (lf 8043735262827291246616) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 1117015860944044084) (lf 15503794375) (lf 15503794375)) (node (lf 8523735119) (lf 6272586616372495335436) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 119852807553035) (lf 10805715085) (lf 10805715085)) (node (lf 3288719405) (lf 1116994970222805020) (lf 3288719405) (lf 3288719405)) (node (lf 12396644407632502259728) (lf 9371954898024021098554) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007229) (lf 7674584206371291693076) (lf 2007229) (lf 2007229))) (node (node (lf 101715631349909) (lf 981886979388424203) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565532897432) (lf 1026920777309929512) (lf 105565532897432) (lf 105565532897432)) (node (lf 1117015867118911640) (lf 9371981937213971415130) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3162395) (lf 8191102048734865047574) (lf 3162395) (lf 3162395))) (node (node (lf 87046201075363972785569808) (lf 981868287690506264) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691421881) (lf 9371810775139363586092) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859747) (lf 134705745018918) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 1044926383752790048) (lf 3195205) (lf 3195205)))) (node (node (node (lf 614411) (lf 1116976279532273688) (lf 127555698294832) (lf 614411)) (node (lf 1417261) (lf 102258474024988) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 8412580088802280210486) (lf 128107132035269) (lf 128107132035269)) (node (lf 24696717360) (lf 1044925282898968588) (lf 24696717360) (lf 24696717360))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 12013707411) (lf 12013707411)) (node (lf 864788446912544912) (lf 1144024264971190300) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728707) (lf 8486484164185122619456) (lf 1728707) (lf 1728707)) (node (lf 1153061708849987774) (lf 855785094202769428) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 837756402512576650) (lf 1116998269764829248) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399583387) (lf 981901273039798312) (lf 103916399583387) (lf 103916399583387)) (node (lf 696349) (lf 1103464382010146836) (lf 696349) (lf 696349)) (node (lf 3211559) (lf 7674728322658879438870) (lf 3211559) (lf 3211559))) (node (node (lf 11208532131) (lf 1143997876691861528) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545760) (lf 9371954890327439704108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 56631493189671) (lf 134705074077790) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 7674728328156437577760) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 1044949473497317408) (lf 155653)) (node (lf 12013854883) (lf 7379472332187444281368) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 864791188308672564) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1103496270666399806) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 94560953008139) (lf 7453376415266868084784) (lf 1155085)) (node (lf 11068262641749675245580) (lf 123151745089564) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1486230763019452426) (lf 8265042165009354391606) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1666396739890462770) (lf 828759097855049740) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12013756563) (lf 1116987273641295883) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 1117009263874179100) (lf 3959857203) (lf 3959857203)) (node (lf 5704933445) (lf 9150593972437638709312) (lf 5704933445) (lf 5704933445)) (node (lf 17249018081) (lf 7305766418486741418004) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888236565) (lf 981894679258415176) (lf 18143888236565) (lf 18143888236565)) (node (lf 855787295844221098) (lf 1026940568519524392) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 69825364451359) (lf 1103496267847827476) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408169) (lf 8191246163922941165590) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335431) (lf 3375473) (lf 1044931881579446308) (lf 1335431)) (node (lf 125355869642914) (lf 7084369463003828371480) (lf 125355869642914) (lf 125355869642914)) (node (lf 11953868501719538221060) (lf 900825483422728244) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266394310) (lf 5534689831825006821388) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961593105864873607178) (lf 119856096296988) (lf 127556637884486) (lf 9961593105864873607178)) (node (lf 792728653582860428) (lf 102258474123292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 13557596300) (lf 9150593966940080570422) (lf 13557596300) (lf 13557596300)) (node (lf 8523817079) (lf 7305586274501646270484) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558232961156) (lf 125353654517812) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638307581975) (lf 94561490010152) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967005335) (lf 9150593976835685220424) (lf 14967005335) (lf 14967005335)) (node (lf 3178761) (lf 6051225692985136201750) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608588390430) (lf 1035922479140732972) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 9371954918371161129118) (lf 134702523744288) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375413) (lf 7453223280784909303834) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 855785095410728998) (lf 4630618117)) (node (lf 10847144912193109426215) (lf 8043645190834743672856) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 125908377182341) (lf 1026937269984591924) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040681643) (lf 5903633720499123699724) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 1026920777309929500) (lf 11879702695) (lf 11879702695)) (node (lf 16040730831) (lf 9371846811632964010042) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 828750302298767380) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1008906381149601846) (lf 1253401) (lf 1253401)) (node (lf 135801968320663) (lf 116553870114856) (lf 135801968320663) (lf 135801968320663)) (node (lf 2039961) (lf 9150611997831264501844) (lf 2039961) (lf 2039961)) (node (lf 3293455) (lf 8191075027137100775446) (lf 3293455) (lf 3293455))) (node (node (lf 8191210140627843104918) (lf 1117019160485757030) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551833759) (lf 8264979109117012951084) (lf 140200551833759) (lf 140200551833759)) (node (lf 6913040483) (lf 134705745002532) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 8191210137324945391642) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4899282961) (lf 83565568262155) (lf 7305703380186586021930) (lf 4899282961)) (node (lf 1400875) (lf 8412697165899917639704) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 7084387493895012302902) (lf 4899528773) (lf 4899528773)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 125353654517800) (lf 14027202705) (lf 14027202705)) (node (lf 3288703017) (lf 1008911876090232860) (lf 3288703017) (lf 3288703017)) (node (lf 15101206673) (lf 8265042170506912530496) (lf 15101206673) (lf 15101206673)) (node (lf 1720444884563640382) (lf 7305658332095684329492) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 1269787) (lf 1269787)) (node (lf 136352328261784) (lf 1026922976333217832) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245001371) (lf 9372063005305799114848) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326235) (lf 8191147084731138834454) (lf 3326235) (lf 3326235))) (node (node (lf 864779649745617040) (lf 774702701744554008) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691323553) (lf 8043735273822407524396) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 1103486374122078256) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3227975) (lf 1044931881311010848) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3391845) (lf 7010510435711887654948) (lf 286731)) (node (lf 8338730055520019054755) (lf 9371720692151699734552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1008906378532012084) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 134705745264708) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887652997286160605194) (lf 9328558108) (lf 8781541988576371720240) (lf 9887652997286160605194)) (node (lf 1351104630041640972) (lf 94561490010140) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 9371846809433940754486) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 891813890684928012) (lf 2007219) (lf 2007219))) (node (node (lf 29139004497941) (lf 102263909990452) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 1035947767908483100) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 8265096218100487585864) (lf 14295802005) (lf 14295802005)) (node (lf 3162371) (lf 8191237155624174780436) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 1117002667811340360) (lf 1946378261) (lf 1946378261)) (node (lf 855786745484361882) (lf 1117015860944044072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321435) (lf 1103473178237517846) (lf 15101321435) (lf 15101321435)) (node (lf 3244331) (lf 1044949472826228758) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3482023) (lf 127555698196516) (lf 1597579)) (node (lf 125355869642884) (lf 9371765728147973521432) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495683) (lf 1026926274868150324) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 6124985642184786214924) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 125351036682251) (lf 127557308973136) (lf 1433745)) (node (lf 1433647) (lf 119852807651356) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 9371981917422762115126) (lf 5436465223) (lf 5436465223)) (node (lf 8523800631) (lf 6272586620770541846548) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650343447) (lf 139646432870411) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957927) (lf 900814488306286632) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577716375) (lf 9150620998433449492552) (lf 16577716375) (lf 16577716375)) (node (lf 3293449) (lf 7305604289999667413014) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 1144034160575987723) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405471) (lf 7084369473998944649260) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332689952801) (lf 1103496268653133856) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 6494019610548032061466) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 936849888703545382) (lf 10000375941)) (node (lf 127005875298467) (lf 9371810764144247308312) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630151028807) (lf 1008926169741606964) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973564586) (lf 7231799293808627335180) (lf 15973564586) (lf 15973564586))) (node (node (lf 5435957261) (lf 105562176487464) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 864793387331960860) (lf 12819226795) (lf 12819226795)) (node (lf 14966972615) (lf 9371900854828492554298) (lf 14966972615) (lf 14966972615)) (node (lf 3080313) (lf 7453205263087864905748) (lf 3080313) (lf 3080313))) (node (node (lf 2214797333) (lf 1116992772206690358) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 126450682724392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711852233) (lf 8412724223781565628506) (lf 16711852233) (lf 16711852233)) (node (lf 3227925) (lf 7674584207470803320854) (lf 3227925) (lf 3227925))) (node (node (lf 53328528777241) (lf 774702701744455704) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371806279240076607646) (lf 7379562415175108132908) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876195) (lf 134702523793446) (lf 1876195) (lf 1876195)) (node (lf 3408193) (lf 6272631663363885400096) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989886728896516) (lf 900803497418096664) (lf 7453376411968333201450) (lf 1188989886728896516)) (node (lf 11745468587) (lf 9371954879332323426328) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 8264979114614571089974) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 7305631306099873546252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812111379) (lf 94561490010123) (lf 1812111379) (lf 1812111379)) (node (lf 3288670225) (lf 1144019866924613660) (lf 3288670225) (lf 3288670225)) (node (lf 5704933395) (lf 8265096213702441074752) (lf 5704933395) (lf 5704933395)) (node (lf 141304358887615) (lf 7305676346494193844244) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738740763) (lf 954868679756480523) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 1026926274868150312) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122060489179290) (lf 1103478675124649996) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 936849887629803542) (lf 3211553) (lf 3211553))) (node (node (lf 8265006124671624741008) (lf 900803493189976088) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557171361) (lf 9371900847131911159852) (lf 106115557171361) (lf 106115557171361)) (node (lf 125909316706469) (lf 1103496269726875696) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 909828290536620064) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3359079) (lf 828755800930730020) (lf 548899)) (node (lf 55528357437477) (lf 900803493190074392) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161600707) (lf 864793387331960884) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1103512763877933126) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774698310208405636) (lf 105557411463179) (lf 909831590682116158) (lf 774698310208405636)) (node (lf 103915460059301) (lf 900814488306286620) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 8486457137089800208438) (lf 14698504387) (lf 14698504387)) (node (lf 1859795) (lf 7674737324360576057356) (lf 1859795) (lf 1859795))) (node (node (lf 83417800140907063963435012) (lf 116557292929076) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1035951066443415580) (lf 12550824083) (lf 12550824083)) (node (lf 1728663) (lf 9371900862525073948744) (lf 1728663) (lf 1728663)) (node (lf 3252619) (lf 1044943975133790228) (lf 3252619) (lf 3252619))) (node (node (lf 2214830093) (lf 981901276328181844) (lf 2214830093) (lf 2214830093)) (node (lf 105565801365676) (lf 819749693805723692) (lf 105565801365676) (lf 105565801365676)) (node (lf 140202833862815) (lf 1103489670912180246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3440941) (lf 7010483408616565243930) (lf 3440941) (lf 3440941)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 1071984265669754916) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 8043618169236979400728) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 981894675969933364) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117020816129425608) (lf 7010429357724455305228) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1695883) (lf 136348770959388) (lf 1044943977952362558) (lf 1695883)) (node (lf 7449485359) (lf 136347495333916) (lf 7449485359) (lf 7449485359)) (node (lf 6375989323) (lf 8265006138411358617658) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 7453178241490100633620) (lf 2040055) (lf 2040055))) (node (node (lf 1252030385236410391) (lf 864791188308672523) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 1745097) (lf 8486484175180238897236) (lf 1745097) (lf 1745097)) (node (lf 3244301) (lf 6051252714582900473878) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 1035951068658057312) (lf 12819112095) (lf 12819112095)) (node (lf 140200686117039) (lf 8264961094718503436332) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321377) (lf 1103473179177041956) (lf 15101321377) (lf 15101321377)) (node (lf 3522871) (lf 7453250302382673575962) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 9060024331) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 1035927981061849222) (lf 8486403077401597247512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1468229558850879559) (lf 1144034160575987764) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8523735143) (lf 8191029985643268849676) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 1008908577555300380) (lf 16040583343) (lf 16040583343)) (node (lf 5436465225) (lf 8412724206189379584058) (lf 5436465225) (lf 5436465225)) (node (lf 9445854497302812360888) (lf 6125057704176870785044) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349911) (lf 864793392365174842) (lf 101715631349911) (lf 101715631349911)) (node (lf 136902151184567) (lf 864791188308672552) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101141145) (lf 9150612001129799385178) (lf 15101141145) (lf 15101141145)) (node (lf 3277079) (lf 7231871356900223533078) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 864774695634042904) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926223028256) (lf 8412580083304722071596) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 1103492970520854566) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 828753601639006240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 106507) (lf 981868290710913048) (lf 909828291610361904) (lf 106507)) (node (lf 12550791339) (lf 94560953106460) (lf 12550791339) (lf 12550791339)) (node (lf 128107132035271) (lf 7822284278442500816950) (lf 128107132035271) (lf 128107132035271)) (node (lf 24696963120) (lf 7010501415318493364236) (lf 24696963120) (lf 24696963120))) (node (node (lf 5570224147) (lf 864785690750451723) (lf 5570224147) (lf 5570224147)) (node (lf 864788446912544912) (lf 1026930672914726940) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916739) (lf 9371900858127027437632) (lf 14295916739) (lf 14295916739)) (node (lf 140203773386943) (lf 7453277320681902964756) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194820755) (lf 1008911876090232843) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559979) (lf 1008916274136809512) (lf 105016045559979) (lf 105016045559979)) (node (lf 745501) (lf 1103496267310956556) (lf 745501) (lf 745501)) (node (lf 3227941) (lf 7674701301061115166742) (lf 3227941) (lf 3227941))) (node (node (lf 2885984291) (lf 1026904284635398168) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 9150566939844758159404) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342667) (lf 1071957877122252832) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 828759099465662500) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1026904284635496472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734143692867) (lf 1008908577555300404) (lf 46734143692867) (lf 46734143692867)) (node (lf 135805726941383) (lf 134705745363024) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 116557292929052) (lf 936856486981271620) (lf 253963)) (node (lf 97318390243469) (lf 1026915279751708700) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027366541) (lf 8486484158687564480566) (lf 14027366541) (lf 14027366541)) (node (lf 2040053) (lf 6124994653782087483412) (lf 2040053) (lf 2040053))) (node (node (lf 83572884127876) (lf 119856096297012) (lf 83572884127876) (lf 83572884127876)) (node (lf 169328347856916) (lf 1117018059967332380) (lf 169328347856916) (lf 169328347856916)) (node (lf 2023623) (lf 9150566955237920948296) (lf 2023623) (lf 2023623)) (node (lf 3449251) (lf 8191291198819703324692) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 1117009264881107028) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 954857684640104492) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202699612367) (lf 1103512760656707606) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211569) (lf 6272631660065350516762) (lf 3211569) (lf 3211569)))) (node (node (node (lf 303109) (lf 3473785) (lf 7305703377987562766374) (lf 303109)) (node (lf 56628540203047) (lf 9150422813661565763608) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907571875973) (lf 1117002666804314164) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355080093896) (lf 7674512144379207122956) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433759) (lf 9060122664) (lf 1044949475913236548) (lf 1433759)) (node (lf 4228243495) (lf 900819985864507420) (lf 4228243495) (lf 4228243495)) (node (lf 7449862223) (lf 8043681238323460374586) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 6051252713483388846100) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985488019) (lf 954863182198259723) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 100059182432296) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040033) (lf 8486511196778003169364) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1144037459715145824) (lf 14966579355) (lf 14966579355)) (node (lf 140200551866551) (lf 7084387488397454164012) (lf 140200551866551) (lf 140200551866551)) (node (lf 17248821409) (lf 1103489671851704356) (lf 17248821409) (lf 17248821409)) (node (lf 3473723) (lf 891813891624452122) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 83571943637016) (lf 7674737338654227218470) (lf 1630343)) (node (lf 2751782949) (lf 8265096191712208519192) (lf 2751782949) (lf 2751782949)) (node (lf 15503777987) (lf 1144037459110920244) (lf 15503777987) (lf 15503777987)) (node (lf 8523735087) (lf 6493947545257412608012) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 119856096297000) (lf 11879456909) (lf 11879456909)) (node (lf 35737416622121) (lf 1144016568389681180) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448521) (lf 8486529196882861523002) (lf 14027448521) (lf 14027448521)) (node (lf 17181868220) (lf 8191093040436098662420) (lf 17181868220) (lf 17181868220))) (node (node (lf 10805780629) (lf 1008908580172857402) (lf 10805780629) (lf 10805780629)) (node (lf 136352328261814) (lf 1144014369366392872) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 828759098526138390) (lf 3195163) (lf 3195163))) (node (node (lf 123705863954585) (lf 1008889885857382424) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 7822320301741961707564) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1103512761730449446) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7305676353091263610912) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155211) (lf 9060024348) (lf 1071957878195994672) (lf 1155211)) (node (lf 26941055131685) (lf 105557411561500) (lf 26941055131685) (lf 26941055131685)) (node (lf 15638012101) (lf 8486367065097252634678) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 828753600296828940) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 14161191059) (lf 14161191059)) (node (lf 105564995960976) (lf 981901273039798300) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728659) (lf 9150566950839874437184) (lf 1728659) (lf 1728659)) (node (lf 1148553160883421374) (lf 891813891221798932) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 981871590588432522) (lf 1144019867529101376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911276715) (lf 1008922871206674472) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 1103473178103300116) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191237156723686408214) (lf 3227943) (lf 3227943))) (node (node (lf 11476967587) (lf 774702702281457688) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595480224) (lf 8486529189186280128556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 16443572408) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7453376406470775062560) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3342687) (lf 6272640672762163413028) (lf 286725)) (node (lf 15235080355) (lf 7822194189957278826520) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 900819985864507444) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643271) (lf 134705745215550) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 94567328481308) (lf 7674737344151785357360) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 125351036780572) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1486237360290619402) (lf 8412616117599299239990) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2023669) (lf 7305703363693911605260) (lf 2023669) (lf 2023669))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 1144030862041055260) (lf 3557187619) (lf 3557187619)) (node (lf 1531270608053633044) (lf 9371954901322555981888) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 1044939577087213588) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143888236557) (lf 1008916276754251848) (lf 18143888236557) (lf 18143888236557)) (node (lf 855787295844221082) (lf 1117012562409111592) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12913153249393756454942) (lf 134705744871444) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457321) (lf 1044943975268007958) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597575) (lf 3408241) (lf 891813892295540772) (lf 1597575)) (node (lf 1026915284114751620) (lf 7379517368183718068248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940559313576148996) (lf 954868679756480564) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266394278) (lf 5682263784414951669772) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187979) (lf 123154362794012) (lf 936859785516154954) (lf 1187979)) (node (lf 846773498580123788) (lf 105557411659804) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13960249484) (lf 9371954895824997842998) (lf 13960249484) (lf 13960249484)) (node (lf 8121147495) (lf 7674521155976508391444) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558434312324) (lf 136348502523956) (lf 116558434312324) (lf 116558434312324)) (node (lf 65425170161703) (lf 819749693805658152) (lf 65425170161703) (lf 65425170161703)) (node (lf 14161600663) (lf 9371954905720602493000) (lf 14161600663) (lf 14161600663)) (node (lf 3211529) (lf 6272586621870053474326) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 4228112411) (lf 4228112411)) (node (lf 96114251522628260181950494) (lf 1116987273641361452) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843297) (lf 1103486373048336416) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 6272640667264605274138) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 882806693175001126) (lf 2483200005)) (node (lf 10847144912193109418018) (lf 8265006119719660945432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 1035944469373550644) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15235375275) (lf 6124994649384040972300) (lf 15235375275) (lf 15235375275))) (node (node (lf 139277) (lf 100064886702120) (lf 139277) (lf 139277)) (node (lf 12819243183) (lf 1035927976698888220) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 8043735281518988918842) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7010483405318030360596) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 1008906378532012043) (lf 18143619768341) (lf 18143619768341)) (node (lf 7010591510958326464662) (lf 119852807651368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101239497) (lf 9371972926716181774420) (lf 15101239497) (lf 15101239497)) (node (lf 3326223) (lf 1044923084546768918) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 1144050653854679160) (lf 1318945) (lf 1318945)) (node (lf 7084410014100092207262) (lf 8412553061706957799468) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806339) (lf 1103512761596231716) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 7305793443383040573466) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4899282969) (lf 774702701744422923) (lf 1044931881982099498) (lf 4899282969)) (node (lf 90067113590792198824411146) (lf 9371927857734559154200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436416071) (lf 7379535399074901999670) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 6272613637970259607564) (lf 16040911023) (lf 16040911023))) (node (node (lf 936845490254913676) (lf 126453166161960) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4362477613) (lf 1026926274868150300) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 8486403099391829803072) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1720444884563509310) (lf 7674593213570546450452) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 32437673631771) (lf 1144016568389681163) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 954868679756480552) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 9371981942711529554020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3391773) (lf 1044931880639922198) (lf 3391773) (lf 3391773))) (node (node (lf 1008894837821472912) (lf 83566373699608) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 141300197744817) (lf 8265096202707324796972) (lf 141300197744817) (lf 141300197744817)) (node (lf 195719848296484) (lf 1103489672657010736) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 855785095008075808) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3424613) (lf 7305658340891777351716) (lf 548875)) (node (lf 1351717) (lf 819738698689445912) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1026920777309929524) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 1103512763743715396) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731940485) (lf 100064886702108) (lf 1044949474571059248) (lf 9731940485)) (node (lf 1351106279510409228) (lf 819749693805658140) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698504387) (lf 8043735279319965663286) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 936849886958714892) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 105562176487476) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1117012562409111580) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 8412670170690432434248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 7453376399873705295892) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 1144024265575612488) (lf 1946378253) (lf 1946378253)) (node (lf 12953559227) (lf 1144037459110920232) (lf 12953559227) (lf 12953559227)) (node (lf 140202833862875) (lf 1103478675795738646) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260715) (lf 1044957169407737878) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3539313) (lf 7674737337554715590692) (lf 1335443)) (node (lf 1368103) (lf 7084387477402337886232) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 1035933474257109044) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608659657) (lf 6272559594774731063308) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 126450682527755) (lf 7305793463174249873470) (lf 1695889)) (node (lf 3288719403) (lf 123151745187868) (lf 3288719403) (lf 3288719403)) (node (lf 6376005711) (lf 7379562422871689527354) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 828747003763834900) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856673923090) (lf 837769590141796363) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 101717107957911) (lf 954857684640038952) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577519767) (lf 9372062992111659581512) (lf 16577519767) (lf 16577519767)) (node (lf 3326217) (lf 7453178242589612261398) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 1144034161448697946) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117051) (lf 7379517379178834346028) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510223393) (lf 1103503965234642976) (lf 6510223393) (lf 6510223393)) (node (lf 3359031) (lf 828755800259641370) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 999900283486847014) (lf 11074117765)) (node (lf 127005875364007) (lf 7822320290746845429784) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468216364308684866) (lf 1026940568519524404) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 15168258218) (lf 7305586270103599759372) (lf 15168258218) (lf 15168258218))) (node (node (lf 270353) (lf 105557411561483) (lf 270353) (lf 270353)) (node (lf 16040452267) (lf 900822184887795740) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 8265123232001670463546) (lf 16040714439) (lf 16040714439)) (node (lf 16712130793) (lf 7674566191972782178324) (lf 16712130793) (lf 16712130793))) (node (node (lf 88520954929301) (lf 1116992772475125814) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651826838) (lf 136347495333928) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14295834777) (lf 8486511200076538052698) (lf 14295834777) (lf 14295834777)) (node (lf 3162391) (lf 8191093041535610290198) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293661) (lf 83566373601304) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1103486373450989606) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 828752502127362080) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989886728962052) (lf 900803497686532120) (lf 7674737340853250474026) (lf 1188989886728962052)) (node (lf 102815948431523) (lf 8486529178191163850776) (lf 102815948431523) (lf 102815948431523)) (node (lf 13490512069) (lf 8412553067204515938358) (lf 13490512069) (lf 13490512069)) (node (lf 1144045712428351662) (lf 7674566187574735667212) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3422724115) (lf 819749693805658123) (lf 3422724115) (lf 3422724115)) (node (lf 91880723694654925561987088) (lf 954873077803057180) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107586627) (lf 8412670166292385923136) (lf 6107586627) (lf 6107586627)) (node (lf 141304358756543) (lf 7453250299084138692628) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85231410240267290920763402) (lf 954868683447631936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814563866) (lf 1116998268757737512) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 120410617757850) (lf 134702523580428) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244321) (lf 999900282413105174) (lf 3244321) (lf 3244321))) (node (node (lf 1008911880453030032) (lf 954846689523728408) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115557105825) (lf 8265123224305089069100) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 134705745100848) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 936849888300892192) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 9518817198302440800260) (lf 3408231) (lf 7010528450110397169700) (lf 9518817198302440800260)) (node (lf 55528894308389) (lf 954846689523826712) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235342531) (lf 900822184887795764) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 1103496271471706186) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 109960223064092) (lf 936853188446388286) (lf 253969)) (node (lf 95119232770189) (lf 954857684640038940) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027415749) (lf 9371900852629469298742) (lf 14027415749) (lf 14027415749)) (node (lf 1859763) (lf 1044949472155140108) (lf 1859763) (lf 1859763))) (node (node (lf 83418980732527781374738436) (lf 116553870114827) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 837769598262853778) (lf 1117015860944044060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1827015) (lf 8265123239698251857992) (lf 1827015) (lf 1827015)) (node (lf 3293443) (lf 7674755343157132083220) (lf 3293443) (lf 3293443))) (node (node (lf 1946329101) (lf 1008922873824018516) (lf 1946329101) (lf 1946329101)) (node (lf 1564735) (lf 837764092583641132) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 1103490770423824406) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 7305631313796454940698) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3408249) (lf 828755801064947750) (lf 1089541)) (node (lf 56628003282983) (lf 8264979098121896673304) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369576645) (lf 1008916274136809524) (lf 15369576645) (lf 15369576645)) (node (lf 136355080093924) (lf 7231790286609372577804) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1302663) (lf 139646432673803) (lf 7674737355146901635140) (lf 1302663)) (node (lf 3154468903) (lf 139646432870428) (lf 3154468903) (lf 3154468903)) (node (lf 7449731147) (lf 8412580091001303466042) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7674539170375017906196) (lf 16712130743) (lf 16712130743))) (node (node (lf 1252030385236402194) (lf 900819990092513334) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 135802102669479) (lf 1035922479140667432) (lf 135802102669479) (lf 135802102669479)) (node (lf 2040021) (lf 9150566961834990714964) (lf 2040021) (lf 2040021)) (node (lf 3260685) (lf 6125039690877872898070) (lf 3260685) (lf 3260685))) (node (node (lf 14966595743) (lf 1035951066443415563) (lf 14966595743) (lf 14966595743)) (node (lf 140200686117023) (lf 8412535047308448284716) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025113761) (lf 1103478676735262756) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359035) (lf 7305703371390492999706) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 100064618266635) (lf 7305793449980110340134) (lf 13221798021)) (node (lf 1035927981531652230) (lf 9150485864056349065240) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1468229558850871362) (lf 1026943867054456884) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7449927759) (lf 1044917586317459468) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436088337) (lf 116553870016523) (lf 5436088337) (lf 5436088337)) (node (lf 1450033) (lf 1026922976333217820) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 8486511182484352008250) (lf 6510223433) (lf 6510223433)) (node (lf 2105589) (lf 6493992585651732906004) (lf 2105589) (lf 2105589))) (node (node (lf 10805780631) (lf 900822189115768890) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297241) (lf 954863182198259752) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711950489) (lf 9371972930014716657754) (lf 16711950489) (lf 16711950489)) (node (lf 3293463) (lf 7305658333195195957270) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919820304) (lf 900803493189877784) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047604256) (lf 8486367059599694495788) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007331) (lf 1103496269055787046) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 7305658338692754096160) (lf 3547567) (lf 3547567)))) (node (node (node (lf 221195) (lf 1008889888475185176) (lf 936849889374634032) (lf 221195)) (node (lf 12550758563) (lf 3489988636) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 8043645207327418089526) (lf 15638012103) (lf 15638012103)) (node (lf 202317522141232) (lf 7305649320498383061004) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10134659219) (lf 954857684640038923) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961004) (lf 1035937872303685660) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916691) (lf 8265123235300205346880) (lf 14295916691) (lf 14295916691)) (node (lf 1153061708850118878) (lf 7674638249566820237332) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 120409073901723) (lf 1026926274868150283) (lf 120409073901723) (lf 120409073901723)) (node (lf 105016045559963) (lf 1117002666804314152) (lf 105016045559963) (lf 105016045559963)) (node (lf 794709) (lf 134705744805900) (lf 794709) (lf 794709)) (node (lf 3309861) (lf 8191210135125922136086) (lf 3309861) (lf 3309861))) (node (node (lf 2886000675) (lf 1035911484024356888) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 8412724198492798189612) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867796758692) (lf 134703463465030) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3178833) (lf 7305766425083811184672) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 7010555471708161441828) (lf 1335429)) (node (lf 125905692565667) (lf 1035911484024455192) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 1026922976333217844) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 1103512764549021776) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385055) (lf 116553869918219) (lf 1071964475802632260) (lf 385055)) (node (lf 103915728511117) (lf 1035922479140667420) (lf 103915728511117) (lf 103915728511117)) (node (lf 13960298692) (lf 9150566945342316298294) (lf 13960298692) (lf 13960298692)) (node (lf 2007269) (lf 6493929535256949604372) (lf 2007269) (lf 2007269))) (node (node (lf 954846693886673028) (lf 123154362794036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347742228) (lf 1144039658134208540) (lf 169328347742228) (lf 169328347742228)) (node (lf 1630359) (lf 9371927884122838220872) (lf 1630359) (lf 1630359)) (node (lf 3482023) (lf 1044949472692011028) (lf 3482023) (lf 3482023))) (node (node (lf 2214846487) (lf 1117009263874179083) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 981879282806980652) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202699612319) (lf 1103490770692259866) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244337) (lf 6493992588950267789338) (lf 3244337) (lf 3244337)))) (node (node (node (lf 565253) (lf 3539321) (lf 7674638259462424887334) (lf 565253)) (node (lf 10846928735012546469922) (lf 9371783742546483036184) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15369674949) (lf 1144024264971190324) (lf 15369674949) (lf 15369674949)) (node (lf 136355080077512) (lf 8191020978444014092300) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695903) (lf 3489988619) (lf 1044949476047454278) (lf 1695903)) (node (lf 7449468967) (lf 954863182198259740) (lf 7449468967) (lf 7449468967)) (node (lf 14027448523) (lf 8265042167208377647162) (lf 14027448523) (lf 14027448523)) (node (lf 2023655) (lf 6125039689778361270292) (lf 2023655) (lf 2023655))) (node (node (lf 12282159251) (lf 954863185889493046) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 102258474123304) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843353) (lf 9150593983432754987092) (lf 1843353) (lf 1843353)) (node (lf 3211535) (lf 7231844335302459260950) (lf 3211535) (lf 3211535))) (node (node (lf 12819095703) (lf 1144037459110920203) (lf 12819095703) (lf 12819095703)) (node (lf 140200551866543) (lf 7379535393577343860780) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 1103490771363348516) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 909828290133966874) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151877) (lf 83564762955787) (lf 8191246172719034187814) (lf 4899151877)) (node (lf 3288670247) (lf 8412670144302153367576) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 1035953265466703924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438291535) (lf 828747003226963980) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14026940557) (lf 123154362794024) (lf 14026940557) (lf 14026940557)) (node (lf 3288719401) (lf 900825483422728220) (lf 3288719401) (lf 3288719401)) (node (lf 15101206735) (lf 9371972912422530613306) (lf 15101206735) (lf 15101206735)) (node (lf 2089087) (lf 1044925283435839508) (lf 2089087) (lf 2089087))) (node (node (lf 12416393365) (lf 1008908580441292858) (lf 12416393365) (lf 12416393365)) (node (lf 1116998273120780440) (lf 954865381221548072) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6376087579) (lf 9150612004428334268512) (lf 6376087579) (lf 6376087579)) (node (lf 3244315) (lf 7231916392896497319958) (lf 3244315) (lf 3244315))) (node (node (lf 123708011454623) (lf 1026904284635299864) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389105) (lf 8043681230626878980140) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 1103478677137915946) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342661) (lf 828759099197227040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1269899) (lf 2684583947) (lf 7305766433879904206896) (lf 1269899)) (node (lf 26941055131661) (lf 109955994943516) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638077641) (lf 9371810780636921724982) (lf 15638077641) (lf 15638077641)) (node (lf 974899) (lf 7305658327697637818380) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 1008900883591462956) (lf 10403111059) (lf 10403111059)) (node (lf 105564995944592) (lf 1008922871206674460) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698569923) (lf 9371927879724791709760) (lf 14698569923) (lf 14698569923)) (node (lf 17249067257) (lf 909828289731313684) (lf 17249067257) (lf 17249067257))) (node (node (lf 981886983952621706) (lf 1144019866924613643) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911276699) (lf 1026937269984591912) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701915) (lf 1103478675661520916) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 1044942875756363798) (lf 3260711) (lf 3260711))) (node (node (lf 12013838499) (lf 6715389545532692463640) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 9150611975841031946284) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 134706147819630) (lf 65427854647335) (lf 65427854647335)) (node (lf 3391829) (lf 7674737335355692335136) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 6494001601647080685604) (lf 548869)) (node (lf 12013887651) (lf 8043555118842196099096) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 954863182198259764) (lf 6644359235) (lf 6644359235)) (node (lf 128108608643239) (lf 1103490773510832196) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 9887580933094851559428) (lf 9060122652) (lf 8191246178216592326704) (lf 9887580933094851559428)) (node (lf 11068262641749675245580) (lf 136347495235612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 8486403093894271664182) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 1044931879968833548) (lf 2007267) (lf 2007267))) (node (node (lf 7748434236364146507923) (lf 100059182432267) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 1008926169741606940) (lf 3557187603) (lf 3557187603)) (node (lf 14295916741) (lf 9371972915721065496640) (lf 14295916741) (lf 14295916741)) (node (lf 17248821441) (lf 7305793440084505690132) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830107) (lf 1026930675263766600) (lf 2214830107) (lf 2214830107)) (node (lf 855787295844155546) (lf 1144034160575987752) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913288357932668928030) (lf 1103512760522489876) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162411) (lf 7674755344256643710998) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3441009) (lf 909828290805055524) (lf 1204363)) (node (lf 125355399856260) (lf 7822239225953552613400) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926681115941660810297348) (lf 981890277923356724) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 123151744991243) (lf 127556906319946) (lf 1187975)) (node (lf 846771849111306380) (lf 109955995041820) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 8486529194683838267446) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 8191029990041315360788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 136347495333899) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503578662) (lf 837764092583575592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577716423) (lf 9150611991234194735176) (lf 16577716423) (lf 16577716423)) (node (lf 3227913) (lf 828747003898052630) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 1035947767908483083) (lf 6375596059) (lf 6375596059)) (node (lf 106115691405495) (lf 1144008871808237612) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338129) (lf 1103489671583268896) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 828753601236353050) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 891813892429758502) (lf 4630683653)) (node (lf 100617059360931) (lf 8412580072309605793816) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 1117009263874179124) (lf 1630279) (lf 1630279)) (node (lf 15973761226) (lf 6493929530858903093260) (lf 15973761226) (lf 15973761226))) (node (node (lf 2214731789) (lf 102258474024971) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1116992771199516700) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7231844334202947633172) (lf 25233924214) (lf 25233924214))) (node (node (lf 1677910037) (lf 1008906381418037302) (lf 1677910037) (lf 1677910037)) (node (lf 9076653869361651925158) (lf 123151745187880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711950549) (lf 9150621005030519259220) (lf 16711950549) (lf 16711950549)) (node (lf 3178773) (lf 6272631657866327261206) (lf 3178773) (lf 3178773))) (node (node (lf 35736342749213) (lf 1144050654123114616) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371810785588751483038) (lf 8486340038001930223660) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6778806307) (lf 1103475378334548006) (lf 6778806307) (lf 6778806307)) (node (lf 3350935) (lf 7453376403172240179226) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188972293469110276) (lf 83571943833624) (lf 936849888971980842) (lf 1188972293469110276)) (node (lf 10994466657705893576714) (lf 8412724187497681911832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436416069) (lf 7822257256844736544822) (lf 5436416069) (lf 5436416069)) (node (lf 17114718415) (lf 828750301761896460) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 136348502523944) (lf 1204243) (lf 1204243)) (node (lf 3288702993) (lf 1035933474257109020) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 9371846814931498893376) (lf 1728595) (lf 1728595)) (node (lf 141304358953199) (lf 8191102047635353419796) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 32437539397651) (lf 1144016569262653498) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576050203) (lf 981890277923356712) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244874) (lf 1103463281961631756) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490077) (lf 882806692101259286) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453079192) (lf 837753097467265048) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 8412670155297269645356) (lf 141300197744801) (lf 141300197744801)) (node (lf 128108474425541) (lf 1103490772168654896) (lf 128108474425541) (lf 128108474425541)) (node (lf 3293511) (lf 882806692772347936) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3457381) (lf 7674593222366639472676) (lf 286739)) (node (lf 55528894275619) (lf 837753097467363352) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 1035927976698888244) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288199) (lf 1103496271203270726) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11611021453) (lf 102258473926667) (lf 1071984266475061296) (lf 11611021453)) (node (lf 97318390292645) (lf 837764092583575580) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663171) (lf 8265096208204882935862) (lf 1663171) (lf 1663171)) (node (lf 2023635) (lf 7305766414088694906892) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 105557411659787) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1144034160575987740) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 8486457146985404858440) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 7674737328758622568468) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1144024264971190283) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685107373) (lf 1117018059967332392) (lf 12685107373) (lf 12685107373)) (node (lf 17114603743) (lf 134702523662358) (lf 17114603743) (lf 17114603743)) (node (lf 3309867) (lf 6272613645666841002010) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3359091) (lf 1044943976207532068) (lf 1597587)) (node (lf 25841275035683) (lf 7379535382582227583000) (lf 25841275035683) (lf 25841275035683)) (node (lf 14295802051) (lf 1144019866924613684) (lf 14295802051) (lf 14295802051)) (node (lf 136904835915977) (lf 6493920523659648335884) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1302667) (lf 136348502523932) (lf 7453376422963449479230) (lf 1302667)) (node (lf 3288719399) (lf 125351036878876) (lf 3288719399) (lf 3288719399)) (node (lf 7449747535) (lf 7822284280641524072506) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 7010456383720266088468) (lf 17114800375) (lf 17114800375))) (node (node (lf 1252017190694215698) (lf 837769595577647158) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 105015777091751) (lf 981879282806915112) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568218308758) (lf 8265123246295321624660) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178765) (lf 7674539171474529533974) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 1026943869403299936) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 7822239236948668891180) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 134705744969760) (lf 15101321425) (lf 15101321425)) (node (lf 3408183) (lf 7010528444612839030810) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3539327) (lf 127555698212902) (lf 13221601413)) (node (lf 819750800901554310) (lf 8043681219631762702360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106405347394) (lf 1035947767908483124) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 130857051963562) (lf 7453160222693544607756) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 401425) (lf 109960223064104) (lf 401425) (lf 401425)) (node (lf 12819226791) (lf 954865381221548060) (lf 12819226791) (lf 12819226791)) (node (lf 16040845519) (lf 9150566947541339553850) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 8191075026037589147668) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462613) (lf 864793392096739386) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653868811560468630) (lf 139646432870440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711852185) (lf 9150593986731289870426) (lf 16711852185) (lf 16711852185)) (node (lf 3211543) (lf 1044925283570057238) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293657) (lf 819738698689249304) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 8043645201829859950636) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789603) (lf 1103489671985922086) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 7305649331493499338784) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188989886728962064) (lf 954846692946640920) (lf 882806693846089776) (lf 1188989886728962064)) (node (lf 11611234467) (lf 9371972893730832941080) (lf 11611234467) (lf 11611234467)) (node (lf 128106595147973) (lf 9371783759039157452854) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449747505) (lf 6272631652368769122316) (lf 7449747505) (lf 7449747505))) (node (node (lf 1812127763) (lf 837764092583575563) (lf 1812127763) (lf 1812127763)) (node (lf 106114751783085) (lf 981894675969933340) (lf 106114751783085) (lf 106114751783085)) (node (lf 1745107) (lf 8486457142587358347328) (lf 1745107) (lf 1745107)) (node (lf 140204310388959) (lf 828759098391920660) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590831888008332066826) (lf 981890281211904064) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414162721943142426) (lf 1144019866924613672) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 794715) (lf 1103486371706159116) (lf 794715) (lf 794715)) (node (lf 3277089) (lf 127555698081814) (lf 3277089) (lf 3277089))) (node (node (lf 1335331) (lf 981868287690604568) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 8412697176895033917484) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004484) (lf 1103512762401538096) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3195211) (lf 999900283084193824) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3424615) (lf 7453250307880231714852) (lf 1106053)) (node (lf 55528894341157) (lf 981868287690702872) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 954865381221548084) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 134705745313866) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 109955994845195) (lf 127556101013566) (lf 385041)) (node (lf 103915460059277) (lf 981879282806915100) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027415693) (lf 8265123229802647207990) (lf 14027415693) (lf 14027415693)) (node (lf 1728691) (lf 5903633724897170210836) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 116557561364532) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 1144037459110920220) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023647) (lf 8412697192288196706376) (lf 2023647) (lf 2023647)) (node (lf 3318163) (lf 8191264177221939052564) (lf 3318163) (lf 3318163))) (node (node (lf 10477894764999764770828) (lf 1008922874092453972) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35738356244535) (lf 864785690750517292) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587355) (lf 1103496267982045206) (lf 17114587355) (lf 17114587355)) (node (lf 3522861) (lf 7453205266386399789082) (lf 3522861) (lf 3522861)))) (node (node (node (lf 106501) (lf 3424633) (lf 7305676356389798494246) (lf 106501)) (node (lf 56628540153895) (lf 8412553050711841521688) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495621) (lf 1026930672914726964) (lf 13490495621) (lf 13490495621)) (node (lf 128108541542600) (lf 7305577262904345001996) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1433735) (lf 94560953106443) (lf 8191246189211708604484) (lf 1433735)) (node (lf 4228243499) (lf 837769590141796380) (lf 4228243499) (lf 4228243499)) (node (lf 6375989319) (lf 9371810782835944980538) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 8191048004439824875540) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893331) (lf 900819990360948790) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841255) (lf 1116987273641295912) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745049) (lf 9371927890719907987540) (lf 1745049) (lf 1745049)) (node (lf 3293453) (lf 6493974572352735019030) (lf 3293453) (lf 3293453))) (node (node (lf 10671579287) (lf 1117015861950873696) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 8486322023603420708908) (lf 105015911309487) (lf 105015911309487)) (node (lf 17248821457) (lf 134702523777060) (lf 17248821457) (lf 17248821457)) (node (lf 3391803) (lf 7453277323980437848090) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 7674728331454972461094) (lf 1237127)) (node (lf 8486322024707295297670) (lf 9371846792941266337816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512067) (lf 1035951066443415604) (lf 13490512067) (lf 13490512067)) (node (lf 7449927727) (lf 6051225687487578062860) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436219409) (lf 116557561364520) (lf 5436219409) (lf 5436219409)) (node (lf 26941189365801) (lf 1035930175722176540) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436416017) (lf 9150593969139103825978) (lf 5436416017) (lf 5436416017)) (node (lf 2105533) (lf 7305649324896429572116) (lf 2105533) (lf 2105533))) (node (node (lf 12416393367) (lf 954865381221548043) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184537) (lf 1008906378532012072) (lf 136902151184537) (lf 136902151184537)) (node (lf 16711753881) (lf 9150621008329054142554) (lf 16711753881) (lf 16711753881)) (node (lf 3326231) (lf 7674593214670058078230) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919787536) (lf 954846689523630104) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926222913568) (lf 9150449846254446313516) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859779) (lf 1103503965637296166) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 7674593220167616217120) (lf 3178821) (lf 3178821)))) (node (node (node (lf 352267) (lf 1008889885857349643) (lf 999900284157935664) (lf 352267)) (node (lf 6862972516324592599178) (lf 100059182333980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399365) (lf 8265006136212335362102) (lf 14027399365) (lf 14027399365)) (node (lf 202317522141232) (lf 7674584201973245181964) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10403094675) (lf 954857688331354156) (lf 10403094675) (lf 10403094675)) (node (lf 97318457409680) (lf 1117002666804314140) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794259) (lf 8412697187890150195264) (lf 1794259) (lf 1794259)) (node (lf 1153061708850118846) (lf 1044931880505704468) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 120409073868947) (lf 1035933476472012864) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648939) (lf 1144024264971190312) (lf 103916399648939) (lf 103916399648939)) (node (lf 794653) (lf 1103512759985618956) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 7305793441184017317910) (lf 3162407) (lf 3162407))) (node (node (lf 3422871587) (lf 1116976278524985368) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 8486511174787770613804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 134704134553680) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 7305793446681575456800) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 7305703376888051138596) (lf 1597573)) (node (lf 125905692565637) (lf 1116976278525083672) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 1035930175722176564) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 134705745477726) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 116557561364508) (lf 936857586492899398) (lf 647199)) (node (lf 103915460010125) (lf 1144008871808172060) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362766885004) (lf 9371927874227233570870) (lf 114362766885004) (lf 114362766885004)) (node (lf 2007253) (lf 828744804740546580) (lf 2007253) (lf 2007253))) (node (node (lf 116558434312338) (lf 123154631229492) (lf 116558434312338) (lf 116558434312338)) (node (lf 1499191) (lf 1117019159478976540) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 8412724213885960978504) (lf 2023575) (lf 2023575)) (node (lf 3547567) (lf 1044957169273520148) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 1144030862041055243) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1008900880973856812) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 134705744920602) (lf 17114587343) (lf 17114587343)) (node (lf 3260721) (lf 828752501724708890) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 1044931881713664038) (lf 1409392645)) (node (lf 10847144907794660253730) (lf 7379562404179991855128) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14295801989) (lf 981901273039798324) (lf 14295801989) (lf 14295801989)) (node (lf 16040878283) (lf 1044916486805815308) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 9328558120) (lf 1044957172628963398) (lf 1695919)) (node (lf 7449600047) (lf 981884780365135900) (lf 7449600047) (lf 7449600047)) (node (lf 14027448519) (lf 8486403096093294919738) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 981884780365135883) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 105557411659816) (lf 135802505322663) (lf 135802505322663)) (node (lf 2040009) (lf 9371954912317672259668) (lf 2040009) (lf 2040009)) (node (lf 3244303) (lf 7305631311597431685142) (lf 3244303) (lf 3244303))) (node (node (lf 14966579351) (lf 1117018059967332363) (lf 14966579351) (lf 14966579351)) (node (lf 140200551866527) (lf 7822257251347178405932) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214564843680) (lf 1103496268921569316) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162431) (lf 936849887898239002) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2751668241) (lf 83572212072472) (lf 1044943976341749798) (lf 2751668241)) (node (lf 3288670245) (lf 9150539907251877609496) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1117018059967332404) (lf 1646665) (lf 1646665)) (node (lf 13503584176538181550126) (lf 7010456379322219577356) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11879587985) (lf 123151745089547) (lf 11879587985) (lf 11879587985)) (node (lf 4362477615) (lf 954868679756480540) (lf 4362477615) (lf 4362477615)) (node (lf 15101206729) (lf 7822320312737077985344) (lf 15101206729) (lf 15101206729)) (node (lf 69826438225983) (lf 6494001592850987663380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12416458905) (lf 1026922976333217803) (lf 12416458905) (lf 12416458905)) (node (lf 136351858475160) (lf 981886979388424232) (lf 136351858475160) (lf 136351858475160)) (node (lf 52232909840411) (lf 9371972933313251541088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 7305703369191469744150) (lf 3277083) (lf 3277083))) (node (node (lf 123708011454617) (lf 1116976278524887064) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691389089) (lf 8265042159511796252716) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848542244) (lf 134705745051690) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162439) (lf 7305703374689027883040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1400971) (lf 9328459804) (lf 7305793455477668479024) (lf 1400971)) (node (lf 24741897609229) (lf 116553870016540) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249747652) (lf 7822320307239519846454) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 811059) (lf 7674593209172499939340) (lf 811059) (lf 811059))) (node (node (lf 12013723795) (lf 1008900880973791243) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1026937269984591900) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8412724209487914467392) (lf 14698569875) (lf 14698569875)) (node (lf 17249067233) (lf 936849887495585812) (lf 17249067233) (lf 17249067233))) (node (node (lf 981886983751221386) (lf 954873081225707592) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015911211163) (lf 1144030862041055272) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 134702523645972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 7453376400973216923670) (lf 3309863) (lf 3309863))) (node (node (lf 15235063971) (lf 6862963498122637312024) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 9371972904725949218860) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 1103489673596534846) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3211615) (lf 1044943975939096608) (lf 3211615) (lf 3211615)))))))
set_option maxRecDepth 524288 in
private def p37843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4874096525d80ee1c4a3f1c0a30e7e20c43f1922ca4b71f7c391525980f21c5c9185257905a1f543e983d6a4ab1d6c3f052538d46467a928d1df03ad493e20184868eef1ddc0515149856a4522926c0e32491492e3f087ef90821fba924c07f0582030239dc0a30e7620fc391806b000a08aa90cc5fb2431491e051873b0e7e20fc41887230fc649160349243800e1132920c0590586030291fc46709b148e60d28075247148f605680bf05ed48ee1919152a47303bc1918712a46f00dc0445235815a0bea919c7270f1548c62548403245f1194227522ba456028a916c46508a545368a680a2a4571cfc914c72700d5489e2dc84e48e8b1d1405146df8dbe1622912c27905ed488e0a4812ea44302a490fc0bb05ed487618f824ea4371c9c3fc52198e2e114a90bc73b014508ae115823ea42b1b441ae521384b600ec03352118e4e1e72907c149019a09741579152a41b066405480bb0dbe0e8c905c3cd05f5454e8c488030efe08f4007800522a54626395875523111dde3bb8242a413052409952078dbe0e8a3e1c81d0f854576051915d03ad481605480bb05f5480e13c82f2a40303bc0d1807706ce0c8c0b691f123ff460c3ae5163802a028c8b1870e8f1f200c3c747db90621f6a8fec1fb054947ee07a91b88fd31f1c3f447198e32028a8fcc04d052a47de0fd82208e7b1cf405150e381461364871873aa3eb474c1eb517183f245c28f9c7270e6547c6077812c84cb0d9c132482980b220a28f7c2c5078d47b603b8264a3d709843c2883a8f4b210c3d251e985c20f5a8f3c39907a147961eb91e38fa61b2c3ea883ca3c321243dbc8430f6d477e8c1876ca3bb20743c651cf81b6473a8edc6d106c5476606f82faa3af1fec3e387388e6f1e3c4018736a3ab0b0c17d519980f6036c14d9198a3a720dc3e651d1907a44b238ac8030e29473e14d82f6a39b0b0c12751cb8f521e164158784a28b028c8a2806890530b0c41451a7860608448d351c985d20f4241bc839106d1d0e3a180a2a38f467c18d51c58f5e210c3db836a8ffb210c3fe510586060c6a3e4c30306d51e1e3c3910505d91ed61e887c90f69470e1818318a3830c241cf836aa2f303648bc4845908e211489b51bf86061c861b587210f6946f626180c0a377133c2d15143815202bc8a151b980ae06f41988140a36f0c0c8d3465d8e821df4051865d048946d613391b38146458c3c451b1907e1e1a8d7c1f50bf609128d6c8310ef546ae3b6872790621c9a8cec25d233946a60a481d0a34f0c648d2d12106d5468e42387b4a34303842dc81eaa33f44d4363519d8072019a3d2c7a506311cc64208730a337433c4045199809a024a8cbc07703ea4634133917f8ef245ee42087888eef45fc3bd47198e7620fc39747178fd2028c38c87448e1b1ddc3bf870d0e2e1c8c3f3917aa32b1cfc051517ba2f601aa8c9c0a3089e1cfc8c8c8310fc5463e3bf88030fcd46360fa823ea317100c22a518980ce000c0965187810a0bb4398879b90821e6a8c2c081097a03028c0d181014545f68be80a2a30720c43a851818ea245fe418873ea2fb1d0487b812c8e27028c39f87130ea204d23d0c7170f4145ee003844ea2f301ec8a1474d907e1d328bbc03b019a05248bac06722e7028c8a2d1450e4545c61678059065e093a8b7c81d0ebd441e88382eca29f453c3bb516d834604b28b5c83f0eed1d6e420875a8fbf20fc3ef516981461cfc8b3c7130fc611328b2c0a30eb6458e420873ca2c30f8c1e3515f8ed2074a8a6d14d0e8545768a2876882fb01f40be515b81de4566051873f22af1c4c3a8812ea2ab03d40a047538ea620743be5153825a019c8a8c74d229f20fc391474990821d228a6c23d22971c5c3bf422b8efe028c38b87428447088c00e822aa29307d411e514785da028c3cc9145907e1cea8a1c04b0125450602c82cf105307e4127471d8e3a20a289fc01f006208820c0c07d0301434635190d08f671b041a88139061a0d2238fc71f0f65448689087b4a27b080c1028698a2771c84422513982720d2a89bc6a30dc9446688c87b4a26b20d4899c8430f491c6e41b871b0f9a0f42390c72110661b22898c2d507a144be084831aa25b1a8c364512b83fe00ca3e4c7210f9144a635586e4a24f073c1e9512587a60ca4891c7c90f5b211c3d647a78f4e0f4c38d87cca243211c3d1511f86020c6a88ec301046e0c9a88dc6af0ded446642388328f631c6c3d88328a22f20e43d35115859609da889c4910939444637e86d2a21f1aac1ce8326a21b07ec1498276a2170eb41c251098a52148408351078eee441641f8798a2070e3c1c447bf907e1efa880c70121ff0e4436d50fd815a02f40f250fb80b61af422e50f98fca43de40e8752a1eb1174879c6050c1e1a62878c0b3017200ca0ffc1fd03fe1a62877c6d121db057c2ac50eb899e03020f6c0a7016a07a20f3c1ed0152079a2dac5b521d3130427250e781be0fbc17d50e589b21f7c871c83f0fe94386163866c8b7b16f436d50df8982139405485a2a1bb1c1c36d50db897e016c235840908b943661008276a1af1b1c2ef90d5906a202e421880aa1a71a2436d50d18d8e1b8c41990cf908e2112866c10502f5432e35386c889eb13cc27a8032a19319f418c50c785ca19e2862c309072e0da2861c2010592095a860c2e50509) (ReplayFast.packedGroup 6 0x1cc03b933aa6c31a8c2e584910ace4d843235369887a14329b3c13926cb1b0429753638d820d229b0c6510af61b8299cc301073a0ca24d3c8350d8922b64d388ac936b10f42f949a78aee26d499c89a726bf1244980535d892215b29adc7b9222e44129acc27122054d5e2e58646a6ab12442b353538b9e00ca9a8c43509494d3e16583c6a69b1a7436d534ba68a0c6a9a4c4190bb94d1e2e785cd00654d1633e86c8a68713c42b3534189ee15a299fc38f0db54cf68e983d2a6770b9414453398ae622b299bc37525f94cd61388648a66709c41c1533186060dba997c8370d910dc6184839f06e14cb63f3919122964654005823ea65701e425a8806a65301ec06c80c0a64f0c54992c01b04414c8e0288226a643113c98fd25b00d5497e0da80e124bd4c7641890f902694c6e3a6872ea633063c042531785620f3c1d053158d3a089a989c5d10c8d4c4615883cf0e861f141d0530f8192010c38c530d807a118c227930ba4b601a22cac595261313dc2b35307836e03f40bc45618ac24332982c4ef03fd4c0e0d4832302594c0627b858b0acd4bfe065804301114bf60bc817d020a159a8a6c075057606948a652fba5e245e4025829d03ce049434f85bca5f311f490b52f781c60bda97ac03b00d549c62ec9270a5e7185430d8698a5e3012c092869f07d9104e20a84130d314bbe3f4844c8e8301dc15b83670e810fd616283dd25cd0fb61fa83ed0db54bb625f845ca5d707c490992e9a29e08f2973c0e305f54b96237845ca5c71c8c970c4ad100d4b7e02b81bd01814b761f486daa5b71ae437f858f0df14b6603492d7a3e6021a96ac1b107de054c0f152d38ade074a8afc74d22bd4b462e585eea59f0b1c17b52cd87c64b2e16291d8a5930ae48ca52c78e021bda1f2c3e50db54b161e4830b07114b0e1ee82c505f50eae1d580c0a5830b140e09260a1d70704875523783e6099c91b821aa57f19b495ec5d10c994aee1ff844ca573074c04387310ed54ade2068444a55f133c95752b586820ce434c50eb85a643aa959c5cb0c994ac63a58732a35746ac0e952af8de64a6a956c30306d14aae93180668e8f1d1c3b4811303a24aa618c91330f960f42953c6d10c794a9614f86daa5471b442fb863aa5430f8436d5263a4c61c8a94fc8070e8a1c8c3f4924300d54a76403915ea5370b4c33652998b5e139294bc6ed0db54a5609791ff02dd4a4e0118220a5230d941e2528f86ca05b2946c06b229e4522945c4cd2513102422e528787fe113a942c3df06b14a0e35c86f4a50306f493fc0f5028149f60d180ef025d49ee204846f088949e637982d3079149de2f684448e6b03bc0cd87330e5e1cd48c187590ede04b40b681d1063e49ae1b283cd0789498e3a68820a4b3102422247878f1e099a207c07704f607cc3c3440d881e103434c524f834e201a91fc06722a245b291cc6ff0d72163c37a52378ee61e2a8c3c0c900820a048c3522f8efa43dc09a5223829245b290bc6d10c75483e360834e869b1b041a34345868a1a441a651bfa31e113a8cbc0ef0269462e39387c08e7f016439f4787855a1e1a8c3c073230d1c660398718a2ef1a9c8df465d857a197287ac05b21e9211e2589258908706748bb426580ee0992420c0d1247d20fe03c924e8dbf12ec36f4839857648e2418c4b3231520be0ce926a9057016c9314821833a488a40fc19d241d2076255922e903701cc91b4819856a465a0b6c07502d90226039808884cf01dc133416f80ea05ba0b8c07502e102160398084890701e4241448580f21212043c073010d022e039808a84d301dc134448780f2121a40bc839102d203641c880c8f23210c3c8476590861d9200ac83100291dce41887728e9720c43a54807907e485a385c83f0e151fb641f881a8fab20fc3f647d38faa1f4a3dec7d50f791eae3ea87aa8f2f1f543cb4767900e1d9a409c82b10311fae41587ea901f20ac4074683908e1a0a402c84710251f1e3e3882090071f1c40247fb8f8e1fea3eec7c70fb92006401881e8eeb200c3ba47d9903a20023b7c81d0edd1c3e420870e8ee321043ec471190821dc2341c82f0d05005638880148e1f1c3c00a470b8e1600528fdc367034a0adc1d0516d81de45b28e6c0592399445603f9114a2231a6c888510d80fe44322dac0e10b6917c634e85f0849f0164127425780b2095a129c05904a5094602c825084ab016412a427780fe09da86cc07f21b1117602d845c8283015c0a0409380f6024a2f7c69d0bdd17d634e85f48be71a742f9450d8d3e1432369c69b0da5433603e90cc82f701f40bd417980fa05e20bfc07d02fd053e0a791faa187016486152758dfe1b6a3c3c78704cd49ce02b81b102a605028aac279044105360d88057029a4552938c5d700651e564158794a33b033c8ce479b8562034c1e782ec8f131e6c3c451f18e0e43fa8efc1a523e2477c0e851f1834a0c8c8f8526f836a16cc0f2526d8b46477627b856c8ebf47743af47c590061f123bdc77b10621f023f9c7c70fe51d6641f87588eff01cc06482810082021238ac0150e2a1dfa935c0e9028a04b2934c0db05f5499e03e81bb24c1499610a90d6a36707e41134741a36609a2051c7410145498e07184bf01814986071925f8982030238cc7190111487655b839d15951d4616382fa8e7f028c39f88310ea2)) (q (ReplayFast.packedGroup 6 0x245e22c862692171c1436949058c5a17ba47dc3950ded23de10985e491b7020403e856a9167020403f92b300f600ac00c88b291af467c88248c58ca21b8a445cec31d5a06147184871906a44cc8824127824e21c2442c10f238d21c643888850af2222c47b48b38946128426f84449117217c2b988fa90e321c41c8807b003201fc0148227054d21c643883f107224d32438c39110d301ec03f82a486af203c3d441df8602042c18d412786ae22cc093892f11921a9c48582110602467c18c414d873e4342093c12706ae09e4040801900fe00a40a683ef07be077c434887112524acc1124869816200a4127807f00fa3c947d28fab1f5e0c8c44541df90d2077c1af488b84ba2312434c3eb07e60f7c1f780b10052093c13c808100f6006403f82211116235c43483672566245c46d48d78aee251a434c279003200a4110807f10d24d3448b414d824e0534040807f016602c474488d691d320d489991c2829b01ec03f807d07d223a40a6894d10e301ec03e827f04f6396a0a6c3d907d2222c0b48871029a2412474c3d907d2222c13c801900520884494816911d221c40a6c3670299222e13c801900520884058824f00f601fc446887f11160844494886906ce236e739827d203921c613c8019005208841f483d90162093c77c885f1282236c438891a922f245c108821711c5245e45f82131245241603f8967120a06140c48ebe920b259c03d807f1c5a060c73248e980f601fc73781851f95235e040807f0db61a1c32648a98e0a1a6c36d487180fe0844494886906ce402c12e901c90d340547a3832320090d5e29a835690bf020403e890486af0d5c42f88a9111a15e449e485f90be235c434811110e1235e086810b122d217e42f888b021e227a454c08111ae15e42b8857511464c0445448d7804e0d5c00c811b016200a41278127015e029444f88d70a76079246bc8d706ae21c447481cb0a76265a474cebd1d2e0c8c12e8ec507ba3b02459c963024e23a445981691305253672c82811f5524a603d807f00fa395c7cd827d1f392416278856c91d3253448288e9234e24a24a6c905129a02c4014807d138e093c4748eab042224a24e3c279003200a41104905929a2414734839f135a271a791c07b00fe0a9a755cf9906463c8a734c39100f601fc49491b7041a0a9a72fc03700cd26a638086f89347180c34c498392a626a2093c0af004e05040938953130615cc4d149ad872201ec00c807f0052440498a82a69347150c45949838a8626a24b3c07b00fe01f472c8f8f031e3aaa478c5c90d31224600c8029044d053603d807d12ce397a093c14d015e009c0a0812702ae05540a885371f9a3e4a093c027015e050428f81550a82054429e851912a6053409380b30162029403d807d1282228c44889a3130626b438088f1079613944b384d51f8126b6184896f072a0e7c37c89ac92df1a9c7dc496792ce3b140c48e689123053445189410d4e0c2409380b1015e01ec1e2896f072e2244194896723893e4e2b8889e8f631ec44254e5f9cbe3e4a7e6c16900f601f47c88e5d031e3ab27dcc3290d923e7e38f883c9df3009c00c81229d5f139425048f1872e23c24a9c08100fa4772478c96f073e1c044d648918d4e0c241cb9124829b22444a9814d11e202cc058808100fe3a263808e71a57e192a478c92f015e009c0a0854312c61a9c09388f1072a1b1c41987ad06520c0448548f192a605340578027028239c447881df0aee2572478c90b1192006401483f9072223c411082111f9939c6464807b003200a403e81c507f20e4448588f10442084473881851f3d397e757818f1cbd259e0c181851c65254e01380af02ae05020a6c953125e009c057814101620f149eb8953125e02bc05883c5014a01ec03e814d03d24b6c4b3839d1f723a240c48ef8a7af01ec9eb93db072e4f629edce89030a3f929ecd3d700f60e744b392db12ba0734733818902a23b0a9ebc07d1f223ee40e68397073a257496d8966a7ab0b241008250a7a7454409653d185864f329e7c20704121a629e6c1f904a14f2e258840308aa492c243470b83e21c2a972c40925c94f2625a84030bf611529e3c5fb08a54f1603c84b3100d4f0e15d81ad23294f0612d81f104314efe0dc93bd86fe05e29ddc6a90dc54ee606f93b7836603029dac0df276706d406053b185820bda9d7c2c1051e4eb60fd8276a7573fa4838909103660b141f183c4a7530fbc1ef907c908b211441950d58bca435436353a7a722030403e8388a7434e841b053a58ce64e8e38e883aa74306cc9d0530ba61611329d0c53b03d54e7e26686f4a73b038406c8e3aa63f12ac232931f08a54e6e1ef831f02be0d629ccc037010d4e5e02881208e6f07d4042873723d94e5630f825682db068c077816ca72703442549158a72301fc16580c0a71f03a40778e24a71b040c0c0538b8e1e1c92919d23323d94e2613e938783ea47b29c2c055270717b4113538180aa00ca9bfc6ff0de94df61788391011e0a923c4c2ad05da1e248f6537b855a07cc13d8266a6e713149b95181833a460409942fd83720dfc16583c485eb0bf405582f4a6f3445c3e65377874e0c2c1c153758b86177a404c601100a2022092c0f702f1047e092801b023d4dce208845c8bc719fc2f153718e3a19e29b7c4f10a194db61cc836ca6d7) (q (ReplayFast.packedGroup 6 0x3ce31e863b0b9217ca078c2af0e7a1d0c8d3870f229617f42fc80f101e608f4341812910661b1443c540382ba02e405a80a709ca07947fc45e7a806179ca1ec15d2877008400b811aa873170c2ee5437857648eaa1ac45f0d9a02e40539411286e118ca1a54378172029c02d84e5217950d627290baa807135422f80b9014e500ca19c4e51e3950c6899831ca807135422f80b9014e016ca0184e51e1d500e26a845f08c64af47849403087a1b3431e540f816a029ca07540388be118c95e8f0900b23b9493b8ed904b6500aa17c15f2801179e26a845f0172029c2f384e51dfd179e26a85e702b6117c366805b0ab2142c9f4d2bd2859179e22f86cd00ae179c0a193e908c615642858f6702923f9a2f3c4d508be1b3405c80a700b6179c2ac850b09ca50b684f84632135179e26a845f00b2015c0128021002e008c29b942908c650ac6fb90a920963dac7f6909b2156145c28780cd033a111493b85e720521a6490987230e9a208409980ef063e0c8c7df831506fa4252a15c45f257949de012801724ed4f9e9f293e6a85302e4053805b09ca427aa13c021002e048a98bc5ed262d3e560398037010e1ccc39787272306201c0338233025922ee0c788ba9cc339847ca81891cd539860c781831cc150963a6812ca847016c02b8f3f028e3b22a10c9c70d95507e4298806a6d313bc9b4541d8d461b82a0dc4910c8d506614e82f2a82b0c8c15d91808e2f1c5c22a541387be07aaa08c15d0a161562a07c15f03d544de1cc9136a2b7068c8ad52b1816a00840bd52198f4a20d27f2c215238521c643886ca918302d4053814303d6458a45dc08725620452366c8bb1182503c36886cd1fca14d422f80b7014e016c02c8025002e1194823940b088a18c417d93769fcb1b4405a80a70a8607ac43a846527d11b36a08940f0d9a1b4446080b5014e016402b8021002e050c0f5916302123f941a2834b02420e54185854b12aa25a49f889111fe71e9c8824fe58a7e02d446080a7028607aca0786d11176016c02c805710ae4fc449a8fe91fa63ce47f784ab064603440958fe524f23fcc15e9218a81f230445d940f0a7e14d405a80a7028607aca0980210286005c09080b5014e07ac9f8897f282a2442a0bc013000a4c82a0ac10f1da1504e02d805708ca3e140a48ffea81f22eca079410a2231abc88854118a8614fc43545578aae0482460c543118222ec29f940910d5503e2a194089183008400b814311821b4429a81212802458aa06c05b08ca119c783516380ae3a7a094c12b0252458aa05c46508ce426276ec7230fbe1132460c90b0a7e2302485c6b506a6242a460c70511763b74a0584650286016c02c805700ca417c4608f84a8171acc3694edd926a050c02c8021002e1acc29a897f122204840878ee91222233c00b8023046e26249ec8987044e085476e540989aa21d2318c63109aa233aa03d2130e4608ec40352a986024aa2a02c2e907ad4c361ff930ca07b016c02c900d04be40ea807c059201e097c81e54038aea234a49cc57512714fee9ba835706314f6e1ca834e9d87250c4d9823711b93a7e761814902963a7a761cec3028e3ce245dd3db0a7e22ec9fd522fa45e09129ffc021002e048245dc8bb27fe1b4495e900300ae05247c548bb816a14d428b8143014e008400b81eb257a22eca0181211dfd500e02b9031828e3daa45dc1430da20d4c81888baa7f714d49fd5401816a029c0f253fb8a7e4fec95e90a8a7ff02e405384e527b94fee9ed86d127f54ff60a381491d9d4fee0a18021002e04849fd81471e3d4fee02b8f8ca7b7150c43a853527b54fe632986e0a7ef0f449fac7d3109d4fce899831aa7e3261443581cf12d14fbe0749158a7db05240a58ea4917722ec4308021002e234c090810f1e3923061a988c110c21b4401080170292051c191853502423b441ef8f04a063005c0119031044e4f6402c8065126a262411b9060910f02dc05382fa90cf221c43353eb80b2015c1dd830b069d40c602c906104b640c29f4c05b00ae3da40a48fe8a7cf016481c825f20114f9612e825b20354f8e11593e1802611529efc25d10c14f7602b8f6b02923fb29edc57510dd4f6602d80590b92189a9ebc05b04b640929bbc05b04ba41c298bc0170046089a95ec0b9014e1392922c7290fca119492252958c8619143115229833e4c5a8e2d1510265469e157822a8e1b1c3411f512583460694892519f8d261a5c105519786160e3c1c250f183e2407615e823ea02b136491487f8a0171f6c3f85005a1e211727f1c4cd08b93f662e8864e9f9b184c9e64fcb9fc609747ec4fc18cc617443114faf8d761bda7cec2b3019246527cdd13d049d3e662af81709f27068c8cb4f4783561d0a77cc0d901253b1615a82448b2b06a409a44898912165275fc1a301de060c0a292949d57110c02885f29d13073c739d33d0d9539a60f084e30b7d39961c693769cb7396c73289dd021e2bfa732c10b0222297272dca1b155e0434621486790b621bc0888866910f396c443810f1135396e086810b1225395e02c8251005203024e3c835101617724d4c38d0db5265e35b86f493071a94362496789de258e3608698929b1aec1d889a8928f124425149058b9224124a0c39d07a524f6040807f257924be16a867292534114231904692472034413491b8b92) (ReplayFast.packedGroup 6 0x11a622f80b9014e11a427244eb8b9217ba234c05d02b6016c02b8f770b723fdc0a484d121323c1c0ae90b908d21b443f5887905f320ec365415b85f2056c0a1846508c6017443982f902b6118c02e80570b7213ac75081491d8d13ae17c815b02864f5a17cc15b08ca118c02e845f00ae0be4275940302924af47bc42f988be016c9f4415b88ca118c2f3805d08be02e4053805b05f2056ca1684e5096e14f4274415b88be0174231846502b6057429e84ea90e74f5c78444eba57a3c220adc5e708be0174231846505f212dc05c80a709d21394784805d08c6119405c80a708be179c25b82f909d2139485d857b10e6056a274c1ab0b4a14ec298887910de1b2c41a87fd0a0a13ac274812f0b0a200c3ab487380b6015c35e852f0a123c4217cc0570042005c7b38ea102ba046a11cc5b91fcd056e3688ece80bb056c01080171dd60172078c7d307a101762f382f9096e056c22f93eb0af602d402c8ed701e208e40d5805d1e3a3ba424a849b0b7216dc78c8e3f1da21b6c03c80c5029221cca0a8eb9266e3c1274cc7e110c31fbc241405d82b61b442f382f91dae03c411c81ab096e117c9f5805925ba218474c849b09323b9477a8f1500f2100c02e4e9980b238ec7158e2f092a16e471c8e2700f20524a26486188be4fac25b823903561b4496e8e99092a16e4062803700e606ac25b845f00b218f431d85ed0bee3a6c430806502923af4a068eba90c30164a268ed304be14f44304e9b80b23b7c7608ef31daa0524418925b24253a6676c8ef4847312dc22f93eb016e015c752849b0b7216dc7118e970db6068411c83e91d3908e602b80c5006e3aa402c8e9b002e008c12e82af281a1c647868e9881e33b5c2f382f9096e056c22f93eb00b2015c77f86d1257a3a9477281ab286638ec24c8f1508064b7477a807900bb0abc12e80cf289a46540a1805d232203c422a800f04721c4aa19c45f27d64af476c8ef525bb221c789c3f125b93b66062803700b23b9400b802304ba0abca0687191db23c3613c85ed04493bfe05c80a728653b5e23282f982b6179c02d82f91dfe3c3c02d8f131e361b4402b8ea3035612b406880591dc6117c78691950e4e46b431e85ed1dae096c0f89213108608f40a18ec9063e0c8c1ae83df1e05514e4018584a84f07c411e4f1b80b2016c77182af05763bc478183dd110d3c3602d807300f238dc24c8f0c9dff3c6c0ad4efd8ca617fa75ac05b00ae1a4c346852e9d5b194c1ce93ba85f3056c2f3845f28563c6c02d93eb0b6e1b6c2dc8ec900b6015c75181ab00b23b8c2bd80b5092a126c7868e3700f212cc4398eb125fa016c06680571d46016477180b7014e0d941c6838f06ea0be47818ef106464c42439c149019a3ad20adc87302b6117c77f92bd0a7a4ffa439c15b08be12542f380b9014e015c77e84e50b7205848b19301256221cc2af8eac9dff056c22f8efe9e3f16e495e4eff8172029c29884e482b7016c0ad850b1df6119477f415b8bce117c02c80571e3e12dca138eff1ed6412c0d590ab24ee056c81493dd1fda00ec12d80cd00ce1c8c3ef874d026620840048011280e1152a13c4651e3f016ca138efa82b7056c78f54518d2e1a442974eb581de3ad2a27c0b7016a1c1c37f83c8a89b033c12e82af2897201c8ac87230006019a703ce0f08ce381aa24c1f50455511e1ab85e4a88b0ad48c6544384b64baaa20d43b019e016c02c900d1cfa00ec140881b23e6019aa1dc2d504ba40f2a1ac263218950a60d4923a908b2114896415982b250eaa08c38f02f1503615781f105021c64044844b0e6646b411f43e987d24b9a9fec259234d4fae01280170d3e1a742224ea78d764faa2f3c5e71e2e3a9a9ebc53127fd3fe67f684651fd13e567fb84651ff13c7e28593fe9e37142c7884f178a62509a788c15d27fd3bae285815d02393b3e22f863a8bcf3bac2f38ea708be02e405384651d9e50d427290aa9d9f1194366845f0172029c02c8ecf2822142c93b84e511ba412c12d90289d9f119422f80b9014e016c272942d02ba3b3a775cea71dd63c44366845f00b615640ae940b28513c462f385371d9d3c2e22f863c9dd7179c753850b0d9a117c02d80592822411c851927727ae2372773c67d06353ade41a9133223d3a9e77585e71d9e179c753805b1dce3c3c775853700b63c4ca0680591dc6117c93b8eb71dad3bae753805b1dce3c3c78980d1281a360478880571d46016477185e708be029c01280170b6616c4764819d02923c2c2a49277088a3b5c36d85db007607c412d92130e4a1ca4388876f0436074c0eb8279079a0e4c0498e37030a09fc75883791dd53c2e02d80571d463c442d98ec9029214c4437858b0ae221ca773c05b1d4e3c44766c5af28553a9e22f80b9014e11947538f1d25323c7a753c5e708be3a9c95e8ecc9db7097446e4ecd88c611947668f089d9f21d403288dc9d9b3b3498b8ed89d9b01647728eb784b62372753c45f08c611947534eb5830a3e52753c05900ae14c475a8f1b1dce3a9c785853d0b7249dc76793fd092a3b6c066921310a24c0478b803b03e21c9495884031d6e03bc3874eb58a62016402b858b0b5e3a947728f0924ee16cc76c92b11d9a3ad406693ed01de50fe93192128bfb1b1434188328bcf16942f345f98fca464487b9195001204ba094c5c90be1)))) (q (q (ReplayFast.packedGroup 6 0x46747aa90550e6a417a39bc05b00ae41fc8448f5f0e6b49dc0748501022916c602d805926ee411a089c2d5038e0a7402e814b019a042402d805900ae216c0b085b10e6e416c7c08fc9022605b41b28735079a0f748ef90b08e6b015c02d8f81029600e414b805700b63e0402c905b019a02dc05a80a7242640b4179829b275e09e4749906d010a480439a90b082270674074814b019a00e43ae87590e4e1d2c8c1921302264c0c41783010e8d1cde02e814b0e6d16c602e814b0b621cde7698ea08b63008405a817906ca016c02c905b0b620aec15a90b1277e41b22d8c05700b63e0402c905b0296033401c801700460a5c909902d044209e414d828f1d261cdc836429781d2498a0e3c29d00ba052c06680b5014e016c02c80570042005c0c78183038e416c7c08e931f920674049817904f20d9414b9199052240b4836921303e20ad49194297804202d40bc836500ae016c7c0805920b642146ce919d04ba48ec39190b123624efc9c3906c838f01740c7814b019a016c053805900ae005c233887b052e36547b48f551c9a3ddc049849904f24b747bf8f5f1b3a01e4254919d04ba1c8c39588070f42071c1764297804202d402e846710f605e40c7814b00b60164074819d052e37448238e7d20aa4b7424c903b20b201e425485b11d820dfc3b5900d20a60ac442145b180b6016482c80791ba24b7481d9037055a4e4a14bc05d01d2119c43d818f0296016c14b8e8b1ae24b7474284d3a4c6467214bc0b5004205ec14b829d00b60174084805709a622946fa81611d9a502c36d88670b6212642838566914b117c45293eb25b9229602d8e0725b9134e2698d9d016a00840bd819d02f20d94233814b019a016c24c85631c0e41fc85b86db04ba207c2d584ad24760c7c45290ad289e2162269cd9d016a00840ce817906ca052c066805b1cea134c4524e7580ee01e4835908306fe097491d90ae9b3b016c01082af05760ad483e93bf20c522960538017012609e40ce80e90296033401c805b100e1cf48be872322f6019c8ce876b04623b048f6906290f7060c0a580cd00b6016402b8d9d1cc23ea47dd8f2b1f8a067424c8fc725ba01e42548fb5053f46741579172852f0a7402e805b014e016402b80170dae1b6443d85bf114a3a3c0c18edf08ce39d47308fa91f8a024c24c8297053e3f1c7dd92dd1f623e8403c84a91e561dac15a88429dbf016c7498ecf1f913a3e02e814b1da621ea73ac58b2561229643d805d0296063c76948818732211243dc29d00ba3b344408e8f031e229426a805900b6416c43d8e7504ba3b7c14c90849d1f0a74766888100ba016c7478e611d263a8626a88a49d1f220436c86d700ba3a8473a84d511ba1dac7898e8e9ceb016c02c905b1f9240b40c1825b10f5220602d80591d9e22047498e7d09aa39d476d8e849ceb016402d8e7d0db202dc0538f1311ba0bcc12d82991ce93b3614e805d0296042402d8057213e0584a04488180ba063c05a805b0042229426a8179071e0de44408ecd20d93b3e05a80a70042005ca0880929d9b09f413f8ece853b0a740ce805700b606847668f82853b117c05c80a7053a139200ad18301d220bc11880149dc747cc8ce4ecf8db2016c76f8ed9203d3b1e07488209d1f02dc05394188ed750ec02d903d04b6407a14ec05d0296033401c845f014e016c00b8e8f0eda1c9c033876b1d8e3b3c24d885b0126155414e829f01e650ec8444ecf8e4e052c02d805900ae3b3c7aa8ed781d2455a767c14b019a484c274805b002e008c98a8dbc8ed701740a5876b1d9e3b4e29e885a8ed701740a580cd00721db4393876b0e623b4c0438ed69dbf005c9494ed9816e029c78982f29daf1b6402d80b700b23a2c73e919d02b63a12769c14b016e02d4053805b00b200840c78e611cfa05e48ce838d071e3b4a747c5a500ba052c06680b7016a029c02d802103a6075c0c783cd1d8e39840bc8ecf071e0dd474783cf1da70bcc7424ecf80ba3b1c0c7805b1ae213a2763c183016a008424d84971d8e3b3c980817a9d9f016c6ce84e89d8f029c00b80930306052c0668039016a016c02c805700420a5c14f838f02f23f1c7d08fb11f8a3ea47958401242603a475d87249d73063c75c4ec1814e005c14a80929d7701dc0fa870e9d73031c0434eb1816a0084752c37502f13a8e0c792b89d43005c01192a5044122ee01f80c711753a6e2f788738d2614322f3c5590a1313bc28644e98b6e1b6a0adcf1325cd01762f3857b08be016c02c815b00ba411c77184e920bd017602e803d02b6179c2bd845f00b621cc74d85b91d4206842848f171df514262db85a500b6015ca1e8d811d461b6c75285091b023c4c1ec8ef10fd63c0a284c05b014e005c0498e3700ae3a8c0a48f1b019a02dc97383931de20974284923b030a3c0c1ba8eb09d4b016c02b8ea302923c6c6c080cd016e02d48f8838f25ce3bc412e881f24760c7c1e28f029d43016c7648fe909d23ffa74dd42b10e70174233815b0bce15ec22f805b213e3c3c27490bc8fd70c8c40f4509829246ac03344e98da2057402d80570042005c09085090c7611a635e852e82b30a04044405d82b601742f3805b21323c1c23487eb09d205647fb44e980b6426485a84ad1e0e057402b8f77029213a23f5c05b216a057402b8f7728023e542d5814910e9) (ReplayFast.packedGroup 6 0x8c602c8fd7007207c424c92dd20023f8403c840327164672117c1f104b601cc06292130e461d348b5870b025e112404e823e83db4fac70441d981a64562030c68f0d2e0d3a00ac05d021200548b1802508be015c2328f1f2061005600a80cf018a0094232846300c241d4837849b1d05018600a80cd018a0094231845f0172029c03084e503b2126c11c41d98b72399a030c05b004a119400a80cd1ff237dc05b80a707da0bea00ac02508ca016c02c8061002a50b482590ab24264c5c814401580ba0184012846308be02e405b80a700b200546f99045233a0764837401580ba00e4030806708be00540f6931727cd07b69f580b9016e029c0ecd2e709ca47c417b4015802a12548534015804a018402e8059209e467483c92132056015c7b780e90072019c22f80790962100c0ec874f1e3e3fc4417819d002a08cc8ca41d980ae3dbc02c904f016e029c3878ebb046208bc834917d051e06740d482f31fe20f8c84b416d89620456201848280c31c8c3a68725004a119402e805900ae018408a81d91ed6412c0749303212a0f540b685b303d242a20b6c05d004a119422f93eb0e6200e405a802109323a34043818903da3efc1f3816c87ab0174012846500ae3dac074805920961c943918039214a01e4201870b1d7640a48338ec10941076603081d9022b045402e80570e461d3401284651fda3dac0ce835d81d204ba08ac45f27d602e405384e50e521dbc02e80570b4a16dc2d786db022a3ce47b681a103a6063c0c18e491d9e3c9a08ac05d0e461d3407481151fde07a60d5812e822b0a5c02e40618e461d34012846508c6017402b909b1ece03a403085b910423f9a030c02508c61194a15909a804b117c05c80a700b600940308115281607a208ac05b00c2045485141e9a44e427a0b6c9a902f1045602e805700b601847b4814700b2411c012845f002e008c78f909f01a2045439192132706409208ac06100ba015c02d8f69028e03a422f80251e3e427c06881150b6642840d584ad06ba0e542dd8df5038a029c00b874d0eb204b418f81e927560d9436d8eb1071e3eec049816d03123a2a0f4c05b00b2411c12e82af283d0456030805b08be017401280571ed2051c78f909f01a201648238115214206ac25681e920e216c4157919d283e1c8a0f4c06100ba015c02d8f69028e03a422f80251e3e427c0688115214206ac256835d016a029c1f181e886bb015c02d8f6900b2411c1a2909105760c8c42a917c822b018402d845f004a015c7b48f1f213e0164823857b0d9a13544db811506ba0e54191834512850d7602d9071038a42441f1897123c60f5208ac05b00c2117c0128f1f213e135402c8edb208d018622f83eb27d60174012811500b6015c0af8f1f08361b4498b876b0e6a051c0308f811ebe3d243a48f7106ba1d2c726435d80ae016c02c81471eaa057c01c80a700e60a041ae810b24de4f047c18773095a4f0a1aec1f1055e461c3a383cd0e6646b411e831f06b91d2e05a80a7002e078c0f291f101251d260af80b5014e0f7c0f147478502021239ac05d004a045422f805b07d63c7c20d93170ed61b440af803900ae1cd406880670e461d343a493df1ebe03a498193a920fa503c3a385b3063e421c0d5812c8e93117c02d8f1f08364c5c36881150072016402b8f55207603a402b805b00b23d54068815f10a21dac03387230e9a1d2482982b10352201c2549441093241623a4c05700b601647aa815f07be1d1ca07831f0b6604b40d5905c8e8f0f7c1ae4735804a117c02d8f1f02be045402c905b27be421220dc15f022a106c0a388510e6a0f7ca0785b3028e016c02c905f217a422485f82af01a246740d592e28e6b106c02d805920be42f484490b3055e034412e94288837016c02b8f8487d7009402d845f07d63c7c0e343eb804a0174084845f07d6142487743eb80b600940ec8e0701db16ec36d83eb01d90a7617283d683b3117c78f41c7a172119c85e411587de221a076c0b5014e057c0f1402580b603b47f480251fbe016c6d492dc804b017402d805701da3cfc07480591faa0424a1180b500424674157872323621d349818ff5004a04547358e61277e05e47ed83652711045602e80ed00b63fa402b8f3f01d20424a1180591faa4674391874d26063fd439587a10e4a1c448b582af04ba033c01c845f014e005c049827905da0f347ff805900b63f546d49423022a3f3c14a8fdb2546463208ac279016e02d40f892eb043608fc18f85db0bee0f141e48633071e044e37e86da804b016c02b8f3f01d20424a1180591faa467439187250e221d2439880cf0072045428080251ffa044c7fb841b010e3aec7358fdb23f23f3c3858079092e3fea089c05b0936021c735402580b2016c7ea825d019e117c0538025002e13442338f951ffe49dc2228fcf0bb607c4043821b1cd609e404940ed80ba00e422f805b00b2015c066814b053a071c0898735013a06740cf8f691eaa3e047af846709aa467412e8f771f0a1c8c39287290da245ac3a487110ede07643a38501022a003c076823d12de26dc2a488788e8f015c02d80591eaa009400b9277088a3d242ed81f105ca086a39ac05d0296016c02c80570e6a416c7c090850e6f03a4269473580ba052c066803908be016c02c805708ce13540e9876d0e4e1d2c033876b0e6e)) (q (ReplayFast.packedGroup 6 0x3dde90c86ca9eeb1e9c88f4f73906e1b2a7b8c8350d953db6088831c89d718ac2754f6b89aa19c27b4c6a927f13d9e9ba867304b218027b1d11706393d86611839d18093d7683a8fdd0b5641da7acd43110693d0e0888f429eaf00cc1898f5589f61a627a9c4fb027a4d927a6c111021e274a7a5c13d1e9313ec0834f43839a447c7a0d37907ad3cfe00f82269e7b06bc1fd4f3b886a17ca79cc05509493ade75b90ca9e6f4cf48654f3588823cce10f85f29e6320dc8964f2f8ca64eea795c1af01813ca6087811113b53c9e00a89109e43107c86a4f1f8396291a44ac015112925fe00a897e9e3b073c4e64f1b8d5e1be278cc4bb0e313c5e6d78e1f0b56386a78ac65302993c4635186a718213c3e06890148e8306943a045bb818e16ea77ec6a91df93c3606892449e1301cc7ce4f0781a24c7a782c1ab2639211e0688846838f13440e3415980820562781c1a71f31259e34f89669dff12e49e34efb858a4ee277ac03f2631099615b82649de712c441f46df835a1b7a778c2b9235d271e02a89c68ed706ec3b543d583760f5214fc0db053d3ae601f8eb89dd70b1c8734ee985a24e52772c39d22513b8e0e092789dbf037c96a481b818a206a76dc38d22153a463808e908893181c2244239859608e22b0c1bb0ac13b6637e911a9da70b2486c4ecf8bf61c32766c07500ee4cc2762c69107053b0610b828a9d63042418e4ea58c5614543114ea383f2093a750c30b068d3a5610a85de9d270eb437b4e9187623eba747c21326e93a2e16182549d0b00b400d82269cff491c000800d261539f635c92c69cef07e41294e75900e39b6006844c9cd7172c2f84e618cf24e8c3654e55819e1c32729c697069539468a880689c9f0f7c9d04e4d87fe1142725c27b0f351c36a0b870c9c93133c0e086f30b45391e0fa8ec49c8b165c9a04e438dfe1be20e3c465038d381e35f85c90c45367661b8d0d02222bca6c9c9230ce535c60f882bb0479271e14785ed114b07ec112487b89e215a242dc1bb0249215634c840d10a3175401946e18d461b82404c3cb07920e341c447738c163f8a149c5ed00aa089431e82930d9f1b3c36d476b898e158c2d1474b81fa46e23a4c5d7091e191a3a3c7470e922a2c10a8a9a8e9308441098aae8e8f29cc542821714e91cde35e86228e2306f41e4470b84e20a822fec5c326ea194c40444498d1a1a1c349913d08370b0c12843f3a3fe05c214fc2910463013c049421987fe12ac97f91670e6507b60f291f103c503b635285c3138e1b1a02ec5c30bf900962fd901c802b07b400a802501da086402e845f0172029c272845f08c61194118805707e63d0202ec21901da015c0f68015004a017422f80590072118c232814b04620a7c95e8f571ca24b7475c8ee31ec10a7e22f80b9014e139422f84630462052c066846500ae02e405a80590e6e3d5c24c92dd0db63e1c7b080790962100c157919d0e461f544038487033e06842ad8f731f121bb42d14219802a03b40f6802500ba50bc36c80570212016401c846528561cdc7c58f57262e3d2c12d8f4127da033490987230e4a1cc410c92dd1ec108668b5805700b23d5c0f882af047e112410c8e511d9e3cbc03a80eb0e1508660c7874681db07b400a802500ba117c0768463043213a4118c05727d6364a10cc4630b5e16e422f80b7016a016402b8219013a025414f814b0336067c0d08f8d1ef63cc47ba8f5904624c5c1ba83d9078a3d8c7a6831f04ba4baa14fc057016a00847a181a7035a3c847528f3a8433118c01c85af0b72015c22f8059053e3cf479a8f451e86126c11884b71c863cdc03980c504ba0abc39e88070e621c443918067262e3ccc0f882810e8e042c10c429f88c616bc22f805900ae03340a5841b053e3dec7a98f7d1c9612dc1188ecf1eba3ca4157919d00ea45ca14fc05700b2126c24a8e551c8a394c7278231096e01e414f8e468837052c06680390b4a3a8a0b6c7330ee6086a076c45f004a07b439b8057002a01740848059007211947c58f570da203b47a093ed019a106c2a492771e96484c39187250faa1cc475c8e51093205b47c3441b83da009402b846508be1cdc9f580150e92106c7b0474983da015c012846500b24f7c7ab40eda7d603b239bc05708c611947bc41ed80ba051c0f6873703da14c443a857710b51cde433805c8e6b03348ac46e1a2761b822ddc03f1d4516c60f893fc89a71de411f43f38db60fcca07441b9e260d8a1f5c71b0d950f9e3f9848287ab158c0bd42978d121a14297423986e644320ecc19d03b108ce18f82fc846302e405b80a70da24b9c272863d05ee08be34e91f083db07b422f853d257907b6012846508c6017401c801502be050c22f805903da08c4066822f0466418482b829700ce4b7498b900e8467033422f846308ca07b439b8239052e484c11942398e6e117c231846503da08e4846829b1db108e622f846308ca07b4074931725ba134c840422f88c6119411782391d224c5c74a4239831e033401c801700463b1c3a7873122aa0212117c0e9045e033423280591cfe50fc73b422f819a117c231846503da00e4074822f25564b74807422f88be118c23281ed007203a41178297233a08ce96e90208463117c231846503da00e4074805b00b23e547eb9003046239b498b822f1fa108c611893171fa1) (q (ReplayFast.packedGroup 6 0x1c6a9b8c6c126e152ce885920e8b17162c9a0485589de2152a58c303294552be21e84a4a91b0844a464f558d7a3d52a56c07d00fe0e22a55c3992919524e0409492a953168c3b594a783820e12a52c39d07322ea2a51c39906d552861a3920f06c5527e1cb8c10a93b51b44b1c4f712c5526e936856aa9330b041638648a8eb172c2f89475292f01542f753ab8d2a07f49d55495836e03f40a05325805a4c92a49c40b00651e9e3d38318a9230b3c12853398d564ce2a47c39907a5523693793792385522e246849ca91300549f288cea90f00ec78354858d7e51b434c548387323192a2ec03900d14f96a2e93e5201152061708282a8ff0844130547d8422470aa3dc34b02021a62a3cc0ab01520f1a28bc50f0a2e07faa3bc6c11ea951d62e5864d23ee17c2a36c30d28d951ce1968698a8e3147ca37c5130d31517612f945ca8db0c3c019546b802a233aa34c2d104a1519e83c946584ba413aa31c6c109f60c3c34c54618af61b8289cc6c12271517e3608697068d4d9e9b38558a8bb4f9481c545b80a60482a2cccaf073e31ca07dc0f901f61a62a2bc0ad017a07aaa2ac62b0d62189aa27c4f9082d511e1aa8346a8830c0c1808c6a91d323a4896543f846e443aa1ec1f50e8150ee1cc8f2ea86750c4412542f87324342a16c237180150ae378869887570ea41d55429873a4342a11c6bd0c49507ea238318a83302ac05483c8a82f0b141e4541587764b6aa08c217281b3ddc33f82f8a8170e741e85409875a4b6a9fad3f50dc5500e2aa835889bb138c26e80c0a8031af434c88518ba621429fec42f0a190be617c85dea7f30b9486385ad07ad4fb60a18360a7d7475c26c47378d2a1cda17cc80f05f14fa62cf86f4a727204440587d3104a0f449c986729f630c047d8503b842e40ea858c215216141b610b906ca783085c9e0503ba0762e9a7b1c2171ec60a2a9efc5750ade34229ebc21313c9495e92b8678a7534ea41e853c7a6f20c6a78dc6fd1db2133c78d4fb589b63ed29e0c30127f54ee60258120a75f0b447cd53ab8bde015411053a98e3a1f3a752c5c91d494e8e2bd900ea7430ba473053958d6e1bda9c9c651072a3b629c5c2e505c62d929c4c4f91f9d4e1e32992a288af13e422b8416a7070b941718b66a6ef0b8c339537189f21a629a9c2e31cc14cde2bd86cca63f0ba4597531d85fe3fe298cc32f07054c5e1748672a6030b9433952eb85ca0b8c5b452e389ee1a6296ac83b1026180295cc5c92571245e35e8916a58f08445c252c585a2093a95cc4590e6d4ac635c91aea4ef49dc620520f8272483a478c69d11e14aae172871a99271a9c3528c92a54b1aac37152a385c64662835c2e320d54a4e1718284a4f30c043538326a4ef15c4625526f85c20f42757c07b010202940598eae90d700544355263a4660e0a929c6c526e220ea655c6a30d4e1a946555247870a0e1c03f9232a48b01f403f8386a47713bc7e7523386220c4c019521980f24e4a900c3ad07f147fe26a90c6a3eb0b941e851e38706477e3208698a35f1c041d686f8a25f1a8c8e344e789ce1a0489751aba7ee1b8a8cec211063146669d2912ca31b194c33851878212471a897d12f0a1945ce0ff8220a2c711f42724f639ec61e4a8abc30b07760e0a8aac211200544ee172913189aa3982890c21722371a8c88d500f8dfa403a88dd12d21ae20d433f87a4a21b3d64365510b872a1c6a1abc35726e943be10b821516613dd608581c91ee9436610b8215166d42fe02580db012542e685c8d4f0ae62c5285cc56f0aee2c3285bd0b5155a15cc62550b58ade15dc55550b3842a2cd2858c217165d42be2b78a80a15b04247ea50a995c215bc57150a78d2a0e0a852c30b12cd4286681909f8aee2ba284dc6c9041a3d6284cc1cf13bd42561088b8890ab1af442a509198b242362bb8ab2a10f0c2c1db8382a107034c2d84fbb873a432c7dd88330b52433c894508189e241f602a80510a1941de34d830b0d6a1a62836d117200541ae1088284a0cf419c2b7857315f9419e697857715f5418e0e28f368e371c6c363506186160e2a82fc39d25512ca610b8215165141762bc85710aea2c1a82cc0550889414e34286870c453fb60bd8fed070d40f61088b7ca077085459c50378d6a0d4c1a350318aea2b02402c80510650dd672283750df140b62e186a521ad40a618086ad0d0540962fa85f108824d4a810c395226115962b2869891e31b04478501d821e27527f4cfe9219540560e681c91431403e35786f4a01b085c801c301063140061c688a89fff0e3418583a707093ff616a82a09ff713dc9b24f75873a3dd27fcc20d06313fde27f81770ad13fd610a93749fdf0eec35d86f89fdb05ec9624ec59d8a1be27f4c30124313f9e04882a49fc317247eec6bd0d313f6e0e681c914cd3f5e0b48af29fab3d643644f5d85d23d7278fcf1f15c93f4605e83c89f9f1ae434c4f319e621ee27e4c39111513f1e07b811a9f8b1bf478d4fbf802a262a4b4c01512d13eee1ce8f3681e703cc2fa4fb589c203027d8c10f06353ea634d87030db53e868fa86c89f3b1aac1ce86e29f331c0437a4f958d7a18a27c6d12125593e2e1cc912d22324ab27c4d25322093e1e35b86289f0b3da47c1cf3110953e0621a89049eff194c8684f7d836e03f40bd4f7b841a17ca7bcc0e109c9) (ReplayFast.packedGroup 6 0x3a42752cea5201d5306a608032a997133ca6555098d72168437c4f9f873e1a9c4898f9f2259541e26784c72625529e0dd94a6aa0b1adc3308624922708dc48955038dee3dae3288f6aa07f40fc12e825b204540fe808825f207d54061748b2c97ab2f647978bd4a11712ac257908aa9ff033c15680a2a9fb144c7cd532383f24c8a908d3f704be4842a7dc69f0db5402e200848320161092a7ccbc5172a085459354f7873e0c241b445658aca0e227c8c271070e0e0c34a810307aa1932733d4f71f22399aa69c07f059a534a7e1c19b0342067c7e154f7831e399a767c4b91d9d53d61f78750a9e7031403554f1833e03543a247b5a18a0e5c3da54ef8e02532437c4e679cce060c72e4f9183123e42a76cb8f169a085c59b4c5f8422084c62f54eba9d630341088bb4a9d708541098b9282db0104140816d02b14fde01d93f6a9d300ec034479f8ede1e7a992d3250235539e12e94dea9cb095412883352279538e07d811aa79f4f3c13b52fd83720dfc97e47ff8bda1ffaa2ad3cf2229484690882eca81f1b0c31e515d856245729fbc25f00cd4e8e15d8806a743100c258844ea66700dc034436b86120daa98bc1bb02f1396603b80751cb1134e15a84d2881f38bc714840f1c5949460ce931724a204b298bc1451c614c463ee8738a613172431585f0a3370804164824ea30f0034009822aa2c33cbc17493f693c327846828a4b03962baa4f0c9e1162e072453549e1839e07344f05145858e48d48704ebb88f6485a269cebb09a5446e16882548fff015411445d38ba6116c31345858b0a05bc3ad87fea1771afc2e88624a113194486850858926159a83fcf2f23364dd283dc0d7095a451a820d1a306d53f7e02a94929ef7165c9844e55855e39523d8c6ab0f6244a27b3c3ed03c53b0e0d99160917301fc03d82a311713af630992e49d6b06ac1ae4e9d80fe0b240604e978962100c22649c581d6066c0b749c384ee082432349bb81fa0f524dbc1ab026926ce0a581491d3926be2e58648927324e43e5499b819e01aa4c2c21527f525c6394806892b7174499a45578042005c2a5855692970e5c3e44943897207c48df49398f6e1f22492c111223d244e1848326915f058c8e0489b88c642ea433c86711361acc2998fbe9137219c35e8015113614cc4c4489b8d82219c44d80150d4214cc49a8301115e461c28448af8a66106400a843d01da261a44dc5331e4d21e62bb889a90cf1ae435e86c10d66219c4e18925129602e44e2899b016a029c02d805900ae008400b8fbf0a8221e4090810f115e079488f81cb0f463a5c7648ebd219e17ec19193ba90cf219c05c85751225219e05c86c112721a843648835226624744bf854110ce447a48ec575017123f635c805b00ae13dc2cb852e91bb0c0c3414875a2660c0c2738682817302e446e485986120e5c19340b9923a02e400a898511fa25c431689af042a21d44db88590cc2446c4dd48fd90ea26dc05c88590ca21a4435f86b7128626ec0a690d12546256c1ca88fd132b0e3c999497190ea26dc48e80b900b6016431393d90b8226bc10a82f890eb00544c280b900b6016436686b10c5e15ec75a8626909b172402d805928a902e642689b310b2194435286c710761c7405c931712e102e642c80b9016e26cc352866d0d8e20ec4098651106a44cc4ca8ec30c02170c4d7869d0e02247443a89a912b521d634e8874932b016402b83b10d763a9c1a7895b123a1a2c43ad47d220223f242cc859109b26dc00a853f1309205e2e188491096213440588170e3a3d9a42cc859262226cc35286c710661eb443a89bb1d22250c7618995064e0c244ad83ad1cf9265642c83951cf921d635286c71066433c41a9133002a261402c80570ca63cbc1ca92a31ef60e7c4a1834506a2247443a91052386043c084820d042a26544d7843910e721cc2f94f7b91fa256c1c68f5fa66a09c48534859a62225c417480a7016e0bec42c89b321123dec7ef89b70c761a94363883b0e3a3d7a7efc2e921121b342bd900f1376194c368907a9ef726cc4b882e9014e02dc17d80592082194c4dd8f7b136e4e8c3664f7b92e226cc35286c710761c743c28015130a029c05b82fb05d2422442c93a1135e172c7af826108f63dea7afc01505d2422402d8057046a538c8388f5f211611f4a07847b0caa42147ef907f01a206740a4803d2289538e2fd8672a113016c02c908f211217ec81f53a18d86016c2ed80ed0c6a4e8420c84d108fd4c4602d80590ba23e52900c61f28d11c560f887151ae117f635485fc9e1b12ac78650678e02480282ed05d20cd1c2e1c7870a82b303240ac4ef5818e3bd2149c4790525483615f920ca24b066c892518f833e4c42752c6b11d49090e2fd93c9231e090a8dfc5fb237e0092a70c467007a01a2a6fc77d0e52019c002823ea6170524786846521ee208400880032615537603a915a9e833d0488254db85e20bbc06054d982164412a6bc7450f8e197a335c6b70cd61bdaa6ac1112209534e07091bca67b4cf436354d18606533e08591c6a99b0fdca65c2c7276953261da83b3018148061c69200a78f4f1ca4754c79cca0e9c14783faa98b19247698628a98701ec04084a2a98351b4a3b54bf8d1e1a4408354bd87323052a5dc75b0e4952e630e8698a96f1afc31354b58b9e08742f853dba7b6))))) (q (q (q (ReplayFast.packedGroup 6 0x66415f84b90bf2460403b962d801a38b422a85f727a958ae71f80cd017607e47e693cd1c6e17dc3068e4109724c349c28e34ac53488c7125627a7ee38a2b12d19b00ee38b2b11c28f05ed1cfe0778075033202ec39f5621863e093ab0fc0d1245557f615c8e41055a38bcafa95fcab8f571c716561d85620afc7178e4101c6130c920561b8bee48b2b0cd19b1c59585e16193d104aa578c71444018952100424156158c8638b2b09c009025958460d48323245e465438991ad001e0912917c009001648bab07c07703ea09748d34f9385560b0c1628e2b1c6607d419182450ea63e4ab06c2a304f6097c595560babf6075ab04c3cf0e861f1418f8333245247ec71183651c4a05248be80e702f1581e0ce819f2c0b388c19e8e32ac0307cc15a825b047d56ce0718e3b095612b4ad98e36a29f453c03555fd81be389c0718e3b018602acafe8e2b2c0257fc1285603a2a24822b00c0c301c638ec06f8e272bfa38ac05596031c6e5804128560381be389c0718e3b01864c2ab00c0c301c638ec06f8e272bfa574c71555ff9ace12ac2568e370a4e38f2afec0770292067415a825b2886210ca1b831f095a12bc7188e331c7a39041ee8ee2abf7050c0a495f98282388a935c2ad04f6484493591ecabef571486195f58c1a38faaf9c4711c7557c671891711c5157be007823eabdb11942d78e3aabd7067c1588806abd338941b28178abcf01dc15b9194a49b0abc15a8e2f249a38b2af2c23d229e01baaf1c25b270338c41998e2a881b10349c055e180b2359c9fb80671c5200d40fc803d0066103471a55df9c620ccc71155dd8ab63df2905d20b03ad576e2328e2f01ae097c01d806b0e461f7caed8e4109923a5c71c55db8cde38baaecc27b1c59575e9ce846504be00ecae755d587ba38c2ae9cd67040a080ca5255d18cde38eaae7c0d100d557361998e30ab9712e422955c99d4638a2ae3d19b2b8b0cbc718544980ee5122ae1c31f2b8338b417e8e24ab7f146471155bd81ae0af412e95bb88ca3b3aadcc25904f62062adbc4951c6956d671195b38a5238f2ad8d5a71c6156be12f8e28ab5b464422955a982ae38c2ac4c2d30de65622ad3d5a91c4e49cc0a980fd2b4e389471781a7034a38f471983df1c9e3b8c9ce95ab8cde3902ad4c19b1c4a055ca4a55a7a92a38940cd8edf9dbe389aad2c5fb07fe12e422a49a38c12268a237c46f0ee5399e93793792339222e733888a9a0f32a4683839719b932d6ad28c79073e32d2ad2c39d073231b2a52c51b0a221a625e4cbc917562eec1cf8bd8979352945dc83971791149e29085272279568e8658ca8a35303348d455a18a820d8a881c38f2205567e2968698940b2814acf8a95021e2a2aacfc10b021a2e6a502ca05139604444fd53678daa1a6c34f86890b7e4d9a8d9c69d236535b634d83631ad956760a18362ab37014c09155998d360d8c6bf559793ca27b408889c8ab2b4f549e882a6ab270d8c9b155918d360d6c6fd5259809e4962ac7d1590bf25636008844cab1740ac12d904ea807500c3695103a20606e41c149f1a756088a4f4c9f113d1562634a86411011561e106870aab0b0e641ce8c6aab0715d42bb8a7e93e327c40e781cb14f527c65b481c9150527a64f889e9039a2722ac0c10302f1520e1ce9482aaff3254665839719e555f659f8b2916d555ee5ed857915253f762778fdcaaf3020403f807d07161a5c2b65119a196446486248e3aa9e238aabbc43d2985526e05980af010201f4a4d5575871a52b2ab9c3b125b53f66040807f1fb14f1e18193c6aae31cccab7d1911d2d55b67578435298555ae2858444aad301fc03e9254aacf01fc03e838f070d49561c68386906320c492a8f02aacb174434c4f59842a3d648965563806200bc18a4873887a21caab0d56115a615d456755618aee331e2bc8cc6aabf00bc27e93178ada4c5c2b3555d95d63cbc573555b99d615dc56f5559871e0a44162838903720302aabcb030aea2c52aaac5770aea2bfaaa9d5510ae615c4567555195a215e4662548ba91633342bb8ad0a91715cc2b78ad2a15342a42bb857319e909b61c7924704da498a2dbc42f0b6e522a923c03302ee491aaa7c07f01024aca799c4431e6555362e7821d13694a0e2cb9282a7eb0e649fa948e92730e6449c948eaa8b551470d529b89924a6aaa5d1f3103554c623284672a6155262bd9354aa8f28345138111139d54c6a988e10aa8b1194708554381a24c323d2c80b0bc7178c3d2554181a2033c6f5413181d204c20fbc1f103ee0c62a9fc1f104b60902877cb1d042a2a2284acb4718aa084c5cf4bf5a1de42545fa553d8cfe0c62a9dc69d0d3618d2a9cc69d0d3618f2a9bc213173554d692d8e96aa6709c473255319c16015492c552f857a0abc6f7552d83e254ae157823eaa53004c11f5527a4b601b23ebc7df0fad54963988086aa4706a41ae552181a25382a8fc1fb1fbd496634e869f24b15476581810f1565546e04084a0aa331afc1a75423a8463e5422c863ca39717443245097842a23a27b7d04f1ede0c8c84b5067a39651fa78dc3ad1e363f1476c838d0e02419aa66c3810ac2478a833d4cd20cd545e2e886610c913ff61cb90c507a2098c7fe5515821221c2a89c56d10b6159a47dc3d10ca223eaa88c6510ce1543e10a940caa1b083486b550b8cc2) (ReplayFast.packedGroup 6 0x221c71383cd02920e8c3e087c32306584c05141bd8bf2113209dd14b1c8d018e09d845f03aa38ec06881bd1c6e018c71580bd08ce38d471f92e50a2a17dc305851d1c7a390471183e92a520af4b0894dd1c6606e4712413b83aa38ec09d84ad1c7a06f411dc5151c6d04ee09d8e2703aa38ec06880631c5608ec03a8001001238940db81b91c4638cc0a48e51260508ee11d8e3e8e771fec26c423b837a38dc11d8e410c1638c423a92168477075471d80d1037a38dc0318e2b033254a415e91950e4e01a40019159164d04ee0ea8e3b01a204ec0318e2b033206c40d781b31c4638949c78e3300ea0aec191873b22fa097471895291c5e3bac720413b8bee06f471b8199017a04ec909845d26e60ff42048e391c6a01e401e91950fb610947188e3f0bb64a9a09dc0631c560aec11d82351c66279c8b6813aa42706f471b865d88ea38fa2c3c07700f21cfc71641bf807a38d20dec0631c56197471181bd1c660aec0cc81b71c4a01d40ea8e3b0362389c06a81bf1c7a119425580a30fb246548c885ab017a02ec9098586a44b118495d521388a63bfc36e85f70cda390232ec1d51c761974713920d89560354985465d83aa38ec25580631c5606bc0d98e251c66034441c43e9896e0fa471b41d583aa38cc0d981bd0372389c711938f0cba439e87b88208cbb38fc0ea8e33038238f44f381bd1c4606e49c781b31c4e033432e90e71c6e0fa4712807500c638ac0cc8729242638a490680a287d312ec2598e4107d238e2906c0631c5602ec15a82af2419439e0ea8e330372389403a81b31c4e03340e08e3d037a388c9c789e700c638ac0cc80bb096e07a4a26915b21ee38bc15a87291c5a484c9008e288cbb117c23c8e35007a39440f443e988221dca0eac65d1c4606c471380cd036e389403a81bf1c7a018c71582bb1c7e066405e80a91ace11f471884e50b4a147471b84b701461dbc1f48e2f079e061c0ea43e988fa02f405484e501760fa4274465d9c7e02f4054865d029211f46b8d2271c4d19760318e2b0646066409980631c560c8c15d8199017a02ec3aa90f70f8a452c6b8825b04ba38a47178e3125ee4b9c873828f079a389c71683a3019a01dc0fa8e470dba19742fb90e11c8135c60318e2b0646066405d94371ae245240678e29241b38b47179201851e4bda8b6d15100dd2c9e28e8e2293cf06cc0de8e270292388a39fc6431c7118762389372836b033c9fb413b836606f40dc8e272c52388a031c1b50176359c03195291c8238c419982550c3a53f2031c13b036a06c471380cd036e38940de8e3300c602a405d80670e461cac8d887a10e7e093c8cd81ef03f238b47148e4b04ca4894717473fab9a06d209dc1b5017602d40578d67007600f47148e3503f2094412786bf067604ec20643f1ab8a38ca0edd5d30c2609420dac1db1c82388ca9483f10369076eb2081db07e2388a0edc1f9040238b410180630152389c0d781b31c4a0e2c7198e3106ce53d47168e291c5e0a8c13d8b26836b389c0d98e33036a38f40d78e250176076c1279641063e39048b684bb057e1d5439f87c5019e48320edce27036638cc0d78e2500c6080c1008e2d07160d9c4f381db16c218462bb8a7887e3018c066814907e23904b2081f9040238a4716803b00ce1c8c395874d0f4218447198e4b2c6518460cc861087e30524b1d83f1007658ac71443f18292018c1f880cd03324804033800927a54806a948063033203341f8923f22ea389415f81b91c65018e03192011c4602eca948e411c6258fc1998ea2a40302ecae3831f00c654a40a480651c82389cb1f81af036a07e49e6938f1c7a48042fb8e37136e12dcb1e55c78176093c0fc80632a5258fc7204611825e06e49c7420589723902031c1990176018c9e6825127aa0954714963f1c5a0c7c12f95e31c8201dc15c8e2f1c4638c4ae3832f25ce081471d8e272bfe03440d7938f22f9018e71f8199015202ec2fb860d0c2618447208e370972018c71181bd036e06c47198e251c4e0afc03a80cd261a1cf471a917b2c86093c8cd81ef1c5a099413c82e305ee38bab21c0b5015e359c12595e3067604ec2068e2880c738fc3068e410c2638dc25c8063015202ec12781f91c52097c71782fb2b8f38c412f8e2f07de0f741028e2680c738dc72085f703320c7c09987570fd2114c22a8063001a00448be82bf0572571c7195641817657d4128563f9c52097cb19ce3f2c6638bab1ec7570fd2114ab17c7d90fc954a6a94962f1c4d54a671f80bb1ace05247118e312a5238ac1998255049e1844289913caa5358ec0a48e230a3a38dc0668199037a38cc15f81b71c4a01d48ca91ad232258f477f845500ca54a2b1ec5fb2c6958be0d8962f1c4558ee25c84bb2c7338dcb1bc5151c7958d628e8e36a41b4834717562f8292389c7188e3f017a02a405d90e71c5e19bc71d94e988fa489a1f8c31f233638b415c80770176093c0fc8e2904aa210c71f84b90c2638da102ce3f019a38cc0cc80bb1ace58bc18f8ea3049e466c12a8e311c5208141018e2d0c261844306825f0d3238dc7208e2f0972579c39394e908ca38ec97383e907e2434ab17ce3f019a38cc05d8d672c5638a412f8e2f2c66390415f962f1c6e184c12893d51c5a149c03b8e3d09764602b19c0a90176183496782fb27aa58c61c882a6ac5f)) (q (ReplayFast.packedGroup 6 0x12ec1a080fd1c4a01d41f8919523221d0c8a5851d1c6e17ec1fad3e100490d0607e81379c4a069c3414115ac6a04dc72083f5004e008403181150182030c3108e2b01fa389403a83f10bf612e41a08e2703364cb49f14341818656ec9ce41378a5a04543368d6700c603f407f8101026e38cc1a08e390a5a17dc97986df1c6d0d0631f864306821a6236fc3f5004e008403181150182030c09b8e330c4238ac07e8e2507e2039c258868300ea069c3bb80a3063e45bc1e583651e0514b6013802100c6045406080c3026e38cc07e8e2500ea040407f83f11ace1b7437886f30d3238f40d3863f1c7212cc2af80a30fb216221fac115020203fc0178d671c7e0fd471b847521e90fd6013802100c6045406080c3026e38cc3108e2b01fa389403a83f107ea39042fd825d097238bc77d8e27033638c43a1833107ba2004a0c84058dba197a1fac1151c7e04dc719810101fe359c4d183f51c5a19b407f81010e950fd607e80ff02020454013802100c603046b38e3f1346101406181371c66389403a83f104c60d0434c83f50de638f40d387450fe614b431f8e3887eb018c40483311c610d0637883411011045608a81371c66018c0688e3b019e03347178e2707c63942192c3f51c61045609b8e33022a38c419895a6822b129c05681371c66188471580fd1c4a01d41f88743232a1d148a591910fe60c947208115098a12f471b8e3b0bf62074009802504ba38bcaea82fa822b03f408a8e248d07146471e41159c72129c03a83f10e8a1fcc341855f1c7a132c08a8e368d07129c2424325894e133426784c91c6e38f42968e38826f03f4712807507e2069409b8321064a129c26684cf09921d1471b8e3d1c721fcc296c55f107d0c9609b810101fe359c19289a31c7d14ae3bc8487a2f609a2192c137064a0c8407e8e250c4238ac07f8101080a359c29586990c821a0a192c137064203f4712807507e206943108e2b01fe040420287450fe60c948b780e71ace38f436f8e390abe3c0c1b38e2d0c821a6424384030a5a38da36fce250c861a0ea1e8e2c880b359c2028e3d096e12cc71b8e39080f18fcacf44059ace14a471b8407096238e2192c137064203f471281a500ea040407f83f1005e028c2028e3d064a12ac2948e36864b00bc07f8101026e03f471281a500ea0fc43108e2b0642028c013802100c6129c2028e3d0efa359c71d92611c5e09741928e37096238e420385f7288a5852203c66d0c7e1bbc34c43259ace0c92202cd67095a12dc71b8325a5e657cc7f143218042009c03180c301a203042618e3a826f03f471286211c56008401380631c8204dc06180d1018238ec25f84c1097a38dc71e8e390abe4f24b1786de826f390407e8e25034a1884715807507e244548848743232a452c8c881370a3a38dc2fd8eff08aa004c20384050456091419283211c621a0c41980650d8a38fc3688a70a22b1af408080ff1ace5592884c0ff01fa12ec25c8e3d221238da310d5cd2229186630c86210d31477e6b386bd0d321d8e3038e3e87e31d8c8ef83f1061e359c15f82b71c8238b43209476a3bf1d8c1559115805a093a761cf031c71185e30b94b88ec738ac15a8e2d057638cc88a837f005e009c010801b24660af4720802d1ace19043b18e3d09f63d5c29581068ec738ac15a8e2d057a39043218e39057638cc88a837f1c4a0d941578e2f004e3b0c0108efb1c4e477c71d80a1013a039c2d5855f1e06514c3b151159c560abc7178063004e0aac76182bb1c66008406082b51c5a0af4720802d1ace445432082f128c60f12761c0211c56477c71d82b51c5a0abc71782bb1c660af472080970556039c0318d67099e38f4926952907963b0c1e3831f061e389c1e683dd0c8216aca3d834124a2388aa94c2bd1c82132471c84cd1c6e100c2678e3d056a38b415d8e330142039c1b2837f1c4a157c78187630fe6121a926c2bd0cce39028efc2bd1c82018c261924c8e971bc48ef4711855612b42bd80631ace1d2c19891b91c4a039c07f84fb0a3a147c71b869908ca1c4471c855f1d2e1f843f2875b0fb23c0c2c483650dba0f2a388c331055654a471783dd0e2218fc8078360aa530acc15696151c8153f60d695a7066238caa7ac6351c7d50de25784b9096a38ec71b8e39010220aa1d1c6dd1c4e067418f80c3014a38bc168806302920394718832f1c6658741e783a31c7e1f043068727279a589a97bc0e702f24e3a965c1a90e4e0344af38e2d0e46002440382bb1c5657d49ea52a7835205249099603242f03446b3806908ca38dc71f84492949484e0d480d10002001c001803b025a38a43ab918327a21fa42fb881d1c6e187c7209201895e0afc8ca51bd9c5a01dc39188071c623b7e71981a91c46067c76f51a1858248028b6c25d13353bae16391bc80db1e048b587e90e46113c003806c9ca305548d047e38fc606b40d08e331c4e575496547e388ca034425c82b900ee028c403874521ee1c8c3f48e510fc617ec71593d11d1638a418f803b00d6585c711958d136d1f8e03b82b9097203443f14e5181a21d143f4961a93cf17dc22947418572099a0eac5f703aa38ac16182fb05ee17e61c8959483ab17dc25580d100c617ec72084cf058e438495786dd1c66075492480c11c5a01f40fa87411c49075615d80571c4606a41918e311dd6) (q (ReplayFast.packedGroup 6 0x4cb48c38454820304041fa8e4100be388c03a83411c6e0fc4010802700c60b1c19081150182037c0718e271c760524255915a822b0fd4720805f1c46068c03a83411c6e0fc425384c909861d1471c8e3b0fd2100c232844c820338bc067805f1c46068c1f8807508361cf48bd81151c5605c471883231c660c7c0808163005e006c010802700c612f47168405022a38ac0fa83f51c820fc40318d670dd609a41b283c507b21b6a25ec05f1c46359c0318163297e0fd47208e2f020205c418f81151c560c8c71984bd1c7a033c0d183f100ea106c3a288030e7a1d6c073852b0dba16242af873e8a57018c1e5864306ca3b0a25ec027004200bc00d802d0de656247ab83ca8837017c71181151c5605c41918e33063e38bc08083f51c82058c1a08e37005e006c010802700c612dc2588e3d1c721bcc3218405879648cc40441719c5e040408a8e2b068238dc02f8e230042009c0318171094e12ac060939d103e389a0b8ce2f019e14b2080c0cf07ea390408a8e2b00be388c0d183411c6e0fc4073806305a60b347198e2d06460d9c080852d02e212dc255855b1c7a38ec33485af23750fd608a8e2b00be388c0d183411c6e0fc42fd84b907ea101471780cf0a560c8c3be8e32880b0fd41a08e37022a38ac2fd805f1c460b047c98e2c87eb0d0471b81151c5617ec02f8e2301ce0084013806308360fd406180d1019e054c0608e3b1c5e0c8c26084bd1c6638c471e8e3907ba4a4441843f5868238dc25c81151c5617ec02f8e23034601d41f887430e8a452c3f484051c5e09741fa440580be388c08a8e2b0a5638c41918e33068238dc25c81a307e201d43a18801083617ec03183dd080a0f22295c3410c2a38da20dc3411c6e12e408a8e2b0bf6017c71181a300ea0fc4073831f0e26054e1a08e3700be388c0738021004e018c06180d1018238ec26084bd1c7a3c1471c4115805a14ac08a80cf083638ba08ac1630a56045401681530a5904561a08e3700be00b425c8e4105a2045412b452b805a14ac1678761ab8a093a295c05f02c652fc016852b01a2033c71d8e2f239a0b0c973830f06920fbc0668e268a5738fc303860d0a560d0471b8e410c2b12e4296c05f1c4601d40d180e707e21c4a295c31f233619221a0c05f1c460d0402f8e230a561d847158e31064638cc30a852d0bee0c7c1f8802f0036008401380631ace1df43ec8e2f10560f7471d83c9078a034436e86b7246638fc302860b0d3239040828e2500ea535a3ecc3f1019e185429685f704ba5124716805f1c4614ac1918e330efa38fc296860f0c0a14ac18f802f00360084013802d00c6359c27d8f57078a0f2c88094548efb0b141658e2f1c5a033c12e94488ec314b43a9c6131c7d186e8cd91ca8c2b14b4295831f00be388c017801b0042009c01680631ace1d843a981492c7638c47138e411dd2186c30a8e2b064638cc16983df1eae0f123b0c52d0a56017c7118e3f0c26182c7158e41064609742578e331c5e0c9471d47538132027c29685f700be388c1f880e7025e43dca6f8e2b0c3e58ec720474b9c664e44716461980be388c010802700c61d2a296c02f0a5a117430c95f28e974b040718e3324820c8c71546f18cde4abc7204619ac6e034402f8e23035612b4017852d08ba117c02f8e2307e2039c30c812f22b243dc00089708c3314ac18f805f1c4605247188e270c3238ac191939b1c6518861bf8e2c8c3300b4129452d8a560c7c02f8e2307e2039c01680bf015a129c26584c5097e095c71e8e391c7638ac0d5807901a20c8c7198e3122b2050c72781491c4d14ae02f8e2307e2039c29584a70996131425f8e3d1c7238ec0d5807901a21c4a295c52d1c5e14ac71d802f0cba13ec22e805f1c46039c28a8e3d035604d487b86190292389c9ce92268c33033c2fb805f1c460fc46b394e71c56186430f81031c82389425d94dc8a5b14ac71d802f0cba1174010802700c6038c7759249239514aeb1b80d1005e197422e85f709f6017c71183f101ce359c0d584ad0e2601d49178e251c56040c30c44879d7a38fa203c40700d5112e12e916d080f001411e4341835658da132c7531c8d06fe1f880e7005a1c4c0a9c31f04a504561878f4882031d843e2878f0eba46b40fa832304ca08f417091fa80bf0fc40738d6701fa03fc0808e2500ea04541a0805f1c820b1c16982cd1c5e38cc71680cf06ce054c71b85291c7a101c71c8f03096645920a9c11500be39041688e2b058e38bc12e82cd1c5a054c0fa83f1047e033c1a080fd1c4a01d424387250e7a12c4255844b1c7238ec8b68495037d121e08a805f1c820b4c07e82cd1c4a38cc716836705a2121a0a9c11500be39041688e2b01fa38941698e33059a38b41b381f507e214aa02fc34101fa389403a810101fe0fc46b3852d1c5e188402f8e311c7e054c8798e3682a7018c25c873d01a2033471d8e2707de394202fc6210ef204542968e2f058638ac07e8e25058a38cc1608e2d06ce07d407f838b068201d41f891090e7a1bc471b85fb004a38c4066805f1c4e054c51c46f1822a0d0407e8e2500ea0fc431091090e7a034471d80bf005e117436fc4731c7d188607e8e25022a14b471782c51c660b0471683670586121e71581f507e2121a296c52d1c5638c407f8101005a0ccc8ef82528a5b097406785191c7a) (ReplayFast.packedGroup 6 0x17c03182d50686097c7188e3f1c5258240fc84a706ce12f403483e91c6a015423744bd894e016402f8035007a38d4237d4931d7a38e42588e3686cf0f3c39183670f7e11a61b2922887d3117c23183e92c710d9e02f80630e461efc8fd81791c490d0e2029607063e38bc067805f00c657147198367068638c419983350656388caf092f727a50d9e7198e2d00fa3894830836711910d0e2029607063e033c02f8365061648a43e087c50e4e4624af083431c4510160a495de87e73a2c06f8e2701c638ec1f8ce3107c30c7c199832f0656388c9538e3287470c7c0a043419c7e182c720432d8b9617ca132c03b0566033c767806b1c561c8c02c91b104c90c86716819f2bcd099603182b326f63b3c7168e9d1c55056e0ab81410a26147ca3941538642056c7178e3f098638c413283411c5609741578e27019e017c0318d67074617dc30586030c1238dc23e86d10c7a054c38684631c6a17b471481f1047e45ac39193f7029257ec711832d28dd054e0a98e3d013256fa1d1ce3f25f238c21a0c0ab0c1a095433683330746388a190c4c31c7e018c1a0832087974efc712434182b638bc1578e3f068238c41328e27019e130c23e86d109ca18ec2d785f70c1638f471b8153034204521a0c4c300c60b2c12e8e2a864338ac165c2d10c1a395a132c0e1098653a212bc40908dd056e6b382c702b638c20dfc2c30ec106060c08e2482e306849e24153896e38dc23983e8826b038c77540999c4e04d404c8e2f1c62359c96e41358276018c09a82c724c104ee02f8029003200ac0408e391c7e12c471b860b08e6401204cc1010292026404f805f00c6016402d8e2b1c6e207c3f5825d0962005418f8e331c7201bc77186f30e520f341ea83cb0ede4e3c71283652c16169409d41359c4e38bc08084a700c6030409a8e2b02a638cc0df83a30b5e0c7c71383cf0202027c25380631ace168c0b88e2524121d543e291fb1c5a19044b1832b1c6106fe71983cf0202052404c80a11d4638fc714860d2422430caec41719ace05c20a9ce27026a38ac0808d670de616bc0a981718ed638e42588e370c3e149c128415380c61bcc080938f1c4a04ec1b295c5079504d60808063103e1fac718831f1c661bcc77183cb07c204d209dc09f1c92156c1f98820826b359c4d4410185a20b4c71587eb1c65017e6b383411c6e04047128103020a017c25c84b7096212ac7208e3d1c7238ec31f86990dde16bc3b5405f8202389402f8e2307e2039c010802700c6054c71e8135027639042c384cf018205c471d939d24ce389c717814903b105c60b882571c4d05c61a08e37037e38ac2328027004204ec72081531c7a532c71782651caa17dc02f8e2307e204d40b88587253e06a49578e3284cb04ec72081bf1c56054c71e8021004e095c71394cb04ba38ba12bc13502a638f40b883411c6e017c9858e228277054c71e813502e2040471283411c6e017c7118021027638bc9338e3b04ae4c2c7134257826a054c71e813b1c5e017c71181bf1c5605c41f883411c6e17ec202413b868238dc0df8e2b0bf6054c71e813502e2017c71183f10042009c12e8115033a389c92f95bd1c7504d60df8e2b068238dc02f8e2307e204d412b8e410bf6584471982c5059638bc716825d0cde511471d87810fd24f24ad295b71c7104d605f81bf1c56054c71e83411c6e017c71180e7012a03440678e3b1c5e186416382c1026a390471687550bf604ea12bc1bf1c56017c71183f101ce0b4c1668e331c5a06a4191925c837f06fc0808e25020a040c8ef41bf84ae0b0c71780cf00be388c1678e3303520b247168077037d095e0808e25020a00bc00d8021004e00b46b3824f04a21d8ca4241718042009c03180c301a203042608e3a82a700b40b88e2b04ca0b3cb1081711c560994167805f1c4606ac1a08e3702023894082810307e2039c0168d67136e1d5c3f481530e2601dc03c800d1c5a38e422a85f704ae191419f869882a700b40a9426582e238ac01682650642033c71782c302a7054c20dc5f704a10c867198321068238dc073805f1c4609944db87570fd2460c0b88e2b03560404712810307e200b438995e7001a38b422a82c90bee4d8c12b4321868238dc073805f1c4609944db87570fd2460c0b88e2b03560fc419087132bce58b2190c1011c4a04146b380cf1c5e0b0ca7285f702a509960b88e2b063e017c1a0857b02023894082802d08d2094a0b8c05f1c4605c4191841b1c6505c60b88e2f068238dc1908e410bf6099402f8e2303560fc40738153245e1c4a20dc41b1c4e05c471783411c6e0c8472085fb04ca15ec0808e2500be388c1f880e700c60c7c71883dd05fa0f24716900f00ee03340d593ed22b1106e0b88e2f068238dc1908e410bf6106c132c05f1c46039c16082c51c5a38cc1918265136d106e02f8e23083603440a98e3b06460c94719441b868238dc1908e410bf605c4717805f1c460fc4202d6111c6638c41ee91d8864305c4717805f1c4606ac1f880e700c60b1c190858722b21c4c20281430646389c71983e301be078a202c1711c5e0b1c190805f1c4606ac1f880e7029245621fac5fb04ba04520b8c0cf00be388c0d583411c6e0fc412e81150bf6390471f858700be388c1f881ab1c62039c8ac87130286052418f83231c4e38cc1ef9214822b)))) (q (q (ReplayFast.packedGroup 6 0x574409d847d1c7d04ee71f81d505920b4409d8e370c264bb49b984150c9d04ee0ea82c905a2390409d82cf1c6602fc09380cf05aa0a641248e29081e09941e787131c4d0a6612f8e29049307e49c2413b9c6a118c12481d5059238b409382d5027639dcb068e28827707541648e2d059e38cc09d8e271c621b442dc815f0bcd09260ea82d11c8212e41648e2d00ee0b3c71982ab024e033c2fb860704920b0471c84951c6a00f41ff846305324c82160c4810c9d0a662fb84b9019e017c0318d6704be38a471893851c6a118c227919102b646540d48e2283ab016409380cf00c6075471d91851c7201e41608e37053212c4201825f02a638a47188e41279a45c47518333056617dc7198e2303521c5a160c1d51c76016403184bf018200ac71f861308e64bb214cc1d51c7601640938063053238f426080c102a63904160845f04ca38a47ec93cc8583130427295ed11a10a660ea8e3b024e017c03181531c820a641b381a10356389c711815502810a6620184b10566033c03c83e70e89075671f812703aa076e30695aa83ab076c71b812700c609441f08e56824f38bc1608127068638aa093c2991c7638bc160805b00c60c9409384af0952390471c82c701020302093c46f064a0b2c71682b500ee38c414c8e3b01a238bc160805b03aa018c8ca91ad1c8e0c7c1908e41058e1d44060812707ba55a2190ce2f03aa0b2c71682b5053238ec068846f00ee46548d68e470e861e3c3a287c703ea0c84162865f04d20e7c719446f9c6238bc9618ede864b0b2c71681f5056a38c414c8e3b01a238bc16080bf094e132c2668e3d1c820c84a7e81ab1c450c8603b87430f1e11ba165c2cb04b6149a165c2991c76034471782c100b607540318e310642492416584a7099613142668e291c7a38e472081f100f243c415e914b097a08aa190ce31053238ec0688e2f0582016c0ea8e3f00c638b403b82b5288a46b48a583250642030425384cb0e8638f425ed4fd1e8e388a190c08106422392192ce2d00ee034416382c51c8238cc76f920086431814305864e859712f471742999c5e018c71f82c1097e0b2c715861500b6492471681f508e613940a98e4103aa0bd413c82990ef245ec3a0429985ea58047238e29063e0a647188fa906b50b2e16186131cad0b0630a8763059638dc2958e39092a38d42318e37059614ac71c84951c6a0ffc0a98e4109720754227873f23220c942de82fb1c66389c16080cd064116f61658e3f0c82359c12d82f51c520a642de91628a5738dc16581531c8212e432081d5080614ac0668e270e26113c3f0917b05f60bd416082791c5a07d43a0473f897246fc4a181f51c524684716471388be489a295c0790596054c72082bd1c6e12e419282fb05ea38c416082791dbe38b43a181f50f0d0b2e3208e3703aa018c71d87131c720b2c716807f24924904715875b00ae388c295884705761cfa295c19d035214aa165ce3703aa38ec3898e3924621f9c8a58761059638ac15a8e470eae211c3bac31f2b62388a165c2630e26190471f806308920b2c32747618e2638e471b8e3b0ec21d8e8ea8e2a8ec3075491887e122f607d415a88470ea238c47208edf0e820b1490147139c6e38ec255846501a219040ea87130eb638b417d8e31058a38cc76f95ad2bcd1d6e031888724911c4e3208063010249047158e3703aa1c4c72082c70182015c71196150eaf12ac0688e3107ba38cc76f83232bce46b472347138956119406881d500be018c15e871304b638a471883ef07ba389c719819f097a38b48de95e7232246b42278ef1000e0c7cafd80688e7f5754719471381a256ea377d19b10520a9a32ec3f11c4d18566b386148c8302fc6b382fb0c2b3c4c71845f988ca573a295c52b1c6507562fc8e2b0bee07543a88e410bf638dc32e93730c2a38ec86d84a28c3357ec71346159c7e07543a88e410bf238ac2fd8e370bee19749b98e390c2a38d497280bf05f5185625a803d08ce402c2ed863683ab17e471585f71c7e075496782f71c820b042fd8e370cba18dc9b992b283ab38fc30a81d508ea38da0eac61508be17e471582ef0c3238ec06882790bf612ac0ea8e410c8238b4321828f1c7238a412d803b0dd754d403546419c7a034403b82b503ea575471981ad236918562fc8e2b05de186471d82790bee38fc31d86370bb6185471b85fb08ca0754720821b1c520a3caea8fc521c21324959421b84b607c401d95cf04361dd439546159c7e17dc31b806326e6185432084cd1c81190632893568c2b016c30a80c08c3317dc71f806302a639042fd8e37097e20ac2398615805611722fcc5f705864f449ea85f91c764b9cb1882f68bf317dc9ea8e2d0bf239041a18e370fc6075471e45f985864b3c2fc82fa86870b0c1a14603aa7e162601d914e8b0f050c0a0452da27a0942295c3e31c4d149e7178e29097b0b04b11446f85ee09e43a0446988d205e2203c4ab08c24a1a1d1ce371c560abc06884a70cde390426484cf1c7238f403c840308ca45a402f80630356388c74b87e70fd2452c396806f080e050c1d143e98342389a1f0c2d503f2576c7144367835606b4b02434383b638fa09dce31068638bc15b8077080a033418f833307c2388c71d918101c60b0c03184a7286e490409d8e4086870adc1318077080a581c066831f00b2) (q (ReplayFast.packedGroup 6 0x45d4afd8e271d46090c71441db807a076a0adc1271c66001c71181010156029c02f807700f200040058e2d1c72056c71481fb1fbe38d412481db0e4645ac1348ea31c5509a6191823c84930404055825d049e38aa0edc1010186017c031822b00ce4e7430c415b824e001c7118e3304be056c71583231185056eb128127800e388c71981a90202030c053805f063e049c715824900ee01e40048e2d1c7208040ed8e351fbe38a40ad8e3b273a038c7138e2f029204b20adc05f00ee38b410080791c7204040538fdf1c52002418f80071c4613440ad8e2f01ca090c391874d0b29090e08080ad048504b6096915127ed076e124800900020c7c0038e230352040406181db1c5e038c06f8e3b1c4e119c0a493d300d1076e12480751c4a01dc7168009063e001c71181a90202017c03181db273a389c0a4812d0eaa1f1423441db9c7e076c9ea4249863e001c71181a90202030c0558807232a1c8c8c8918304d2056c1248e2f1c6a08ac12f8e3f1c523f349e68e370bee101a134c0071c460404061805f00c638ec9ce80e31c4e38bc91195e9231d09260038e230352040406188070e4602b405380a500be359c268815b1c5e0394718832b066a05ac7148243abae121c71b416b83f210320adc10101be19720a9c137100e46548be8723235a000c00794e100d2091471a84650bee4b9471b41378202038c71d80071c46030c03b80091c5a04b44e390f71c6a1ca4a7041278202001c711822d1c66030c02f80630d8220e41a78e25061605e208ac53f06c5001e08080c300be018c00380e301be38ec71381150fbe054c09395fb080a38c471583310a3a38cc71b819f0576119473a4127824e04dc7154153820256cc003413b851e0bd2093d5cd000e040409b8e2b07e61af40934137ac6a04543ef8101000e037c71380e31c76030c23284ab1dfe3a5c7208e390c8638b415a8e7f03421a0a093c1150fbe040400380e31c7602ac6b383f30bee3e6c2928e372b6648b208ac101000e359c08a8e2b07e61af4289913d239a4e0408ac723022a096c71f8e291c62017c0318d670da2056c2f485d129e90456080800701be389c0718e3b0186147428c8e371c7a119425581a100de04540a182bb1c621c447194007ac6a38bc09d8e2b055e097400387230fbe45ac0938137058208fc0098450826f001c39187df024e38bc09d8e2b055e040412e916b00be38ec07284ab089a004c11e831f24e638c2093c0070e4638bc09d8e2b055e119471d82c10a32049c71e400780be018c00395a90281001e717813b1c560c7c34182af04ba040425b81150342389c9ce84650bf2112c00392ef0f01045608080c3022a0b0471d8465026d04ee02f80632b5257340a04137a53e00042fc4127896e1f7c08080c308a61154232800d273a0fa44034101826e38dc28e81371c6e054c0808e2d00fe05ac71d81371c6e016c09380630276030416695aa8277049c09b8e3702d638ec26695aa820305ac71d8101026e38dc093813b1c560abc12e80cf00ee51248ca85f70e4e08ac71a840904863f8cad54243824e04ec715825d02d638ec393822b1c6a04dc2368e36845700f423395ce82d704dc71b84bf00b6049c09d8e2b04ba033c031822b05324e44716816b0bee436c71a803d04861fc439391ad00ce04ac8a44243849204dc71b84bf02d617dc22e83fd048638e4080848283030674713416b848638e409b8e37097e018c02d822b05324e44716813b1c5607d40808127055e097402f94450ef245ec3f7826906ca12142ad816b030108ae1218e3900f204dc71b84bf0202016c093813b1c560abc12e80cf00c60b2ca24822b0e950b2e093813b1c560abc06782431c7201e408087450fe604dc71b84bf049217dc22e83fd090508ae0808127027638ac157825d019e017c031822b0eee001418f832322ea161c71142999c6606a40d695b4849304dc36f8e36848704dc71b861d0bee04ec09b8e37024e090c71981011c560abc0679611164d090e09b8e37097e040402d8127027638ac0678063272238b471f847326e617dcb0781d58a3a054e28a8e23035638f2080c1531c46129c09b8e3700b6049c031963b1c82075471e84ad096638ec71c8471230a04046b841d5826e08ea0a9d635026f0a6402f80630492054c18f81371c46050428c815507d238f209bc24902a607547198127027638ac12e82af026e38ec16080cf0e1a018c0d5819d1c7a389c71895ed02be504a095c31f00be018c0a1812b2bf1054e09b8e3b024e033c09d8e2b055e097416081531c821c342318e350486125471c42c18bf6099214cc4b11c7204dc71d829908c656da14cc1371c76049c09d8e2b055e09740678ecf04cb054c7204249824e04ec71582af019e092472084b907e9092609b81531c7504de2238127027638ac157825d019e018cade83a308ca12ac720870d0bee04dc716807f059a030402b8e230492214c94f424983520a647194137827638ac093825d055e12ac06784650e1a17dcade8e41088e0e8c1248e3305a6099414c8e2325be01f409b429983564abc71e4265827638ac03b84ab08ca049c157825d019e4a7a124c13b1c5607d403b84ab08ca049c157825d019e4a7c2558465024e04ec71582af04ba075411e878122d61c8c8b6800725dd07560d487748277049c0ea82d11c82) (ReplayFast.packedGroup 6 0x3dc0bd406380c6419413f902280c70a0413e901880bf0354970400f8cda1324326400b81b60a449d8400789164c4a001c00f063e018c71580071c46000c080800b105238a4afe96188017002c001805f0201003e00580030202003c02fce2f01ca0acc132400f80c638ac00180071c46040404c8e33001e38b4afe8e2903f206fa007c0991c66018c715800f000e388c0058e2702920404061805f04024efc712923f006a00ec714828f0441026608080e31c76018c715800f000e388c0058e270292000c050809d01860afc9098e4100ce1c8c965942480c738c40038e230016389c0a481010186018c714803b00060aec71982af1c5e0f7415a8e2d001e017c71f8099063e48fc1e540998da20d6a031c003057638cc1578e2f07ba0ad409d8e2c801f000c0078e2b055e0aec15a825b1c5e38cc7168e291c620f7409d400f8016389c00180a102020294031800f1c660ac4b0e8e2f1c760fc40ad400f80060284095400b8006040406f8e2f056238cc1568e2d0566390415795f71c55000e080800b024e38dc0078003026e4e72007c16b1c5e09740078e2a8007002c0b5810101ca026471c8e27024e38dc0038e2302a638ac00187230e9a45ac36f93730bee57bc4104099800e388c25a84b30131000e71381531c56001c711814902d604040728e2f0302002c0938e370186019c0ed80031c6a436c2fb90e729cd054e0c08101015657240038e23029205ac71781810202030c055806327ee1c8c39591b10f4207547168e4b02a638ca0eac1810016049c71b87532185003e0b58e2f0016003cad7416b80160404071816b1c75068e23a87728303002c18f81811c5605ac0038e23020238ec9ce80e31c4e207c7174181863e027c0038e230202030c0078e2902d638ec9ce80e31c4e38bc0a491c527ed05ae0938e37026f12b4b1b4127800e388c08084ab097212dc71d939d0133390404c8e3c801f07e408080ab04a238fc7e6860d040a38da005c00f001638ac093812bab8a001c7118101018602ac12a91411c52097c7178e3f01c6037c3098e3b1c4e4c2c71b4127801638ac00780071c46049c0a181491c62389c1979284824f001c711812b030204ac11d87230fbe46c40038e2303463894007800b1c56049c09b8e2f00be080c19b833f03aa38dc0b58e2926f64efc716416b82024e7405580a7014a017c6b381f902d638d420d840684070404095823b0e4646c40038e2303463894007800b1c56049c09b8e2f018602ac02f8063277e38b4af8815383e649aa095c00f001638ac09380071c4604040619175000600ec8be8e29063e093a093c05f00ee01d41e58e2c8017003c0038e230202030c055805f00c6049c1198e2903e2090c39191b122d608f418f8e310016054c717926b1c5a04ac1ef8e27108601d41e5412b80c608cc71481f10202030c055800f024e090c391916b047a0c7c00591b102a638bc9358e2d047e001c711820305fa501c0d18e248017001c71182331c5207c409382430e4645ac11e8e31001e040406181490256389c40383df0015090e1198e2903e200ec093800f000e388c08080c3015a019c0a48e311c4e4e7406f822b0bf238bc71a8e371c7e075497285f7234e4e6c9174233824e001c7118101014e017c12181491c4e4e741198723045638d4124878122961fa4134807700f238b4a8f8e3884d304040038e230292389c9ce80c31e8e38f428a8e3708ca490c2fc4249824e04040038e2304860524713939d04661c8c1158e3500aa09240078e3107be050c11e831f242a38fa124c22b1c6a040405380a500be07bc00280330bf2102471b4233801e001c71182431c62052471383df024e04040618d6722d6002c403812b034606ac8a48e251c7a38b411c837f252e51e2005c07700ea002c7168e25046608f2121c00f000e388c08080c304920f34121872904d21dbc713819d235215dc0eb4243824e0404061806704760004121426987be38c2124c1531c5e049c00780071c46040405580630406090c0d181ab033a389471e8e27273a08ec391916b049238dcade8e411dc61bcc18f83c722921882124c101000e388c0ce8e27273a06ac71e800f0cde0d04378423b8202001c711819d1c4e4e740d58e3d018601bc232823a8487054c7178007289a388a101c0071c460404061807700ea026c7168e250466454a0a9c127001e001c71181010186037c713819d22a638c418f83dd026e01dc03a95c0826f001c711810101be389c0ce80c32895049e00780071c460404061825d04b638bc71f8e291c62038c06f83dd1c76389c0a4819d026e201c39181270006456209bc0071c46040406f8e27033a052403b80752b8604da093c101018602b405380a500be359ca7080691c6a11942f680551c6e49ec36892e5081214dc1b0946d10a9003e0038e230202030c0568e330352003c71780e301be38ec7138149024e38ac19194431c7e054c7144127801e38bc0938e3302b720a4714803b0202001c71180df1c4e05240718e3b0352030c8e6919b040638b4af38727242d003e093800f04be09741248e2903f238aa007c1010186001c7118e330352056c8ca91ad2306090c715832304d2003c2ca4243824e090c01d8e29049f07e408080ab049d090e09380071c4638cc0d481010186056c403872303b638d4055805f00c6))) (q (ReplayFast.packedGroup 6 0x2dea42dc18707a511b656c8ab308da2b1a41fc577159516662cc849123b916661c781630a5615ec42d85631ac616643518391071e214c4f085770af220fc5358cb319d60c0c29b94cf148920fe1c8838f10a63e0c41f4a6b89ee29acab0850d26d210646a886e101da19449898cd493c327845568ad315c629ae89b91e12961278627b89e111e214349b4841915ca1b84076865126262b9a4f0c57513c22a8c554881d0a6e27324f0c4f709025584286936908322b5437080ed0ca24c4c56b45999ac61b6427b838f0a561664ac086990b82158c42d839110a6278458b8575160a14349b4841928422c724f0c4f70ab615dc2bc8c5b1a7e14dc28693690a2a079c4f08a6b0832357c08580ed1d924f2c7654d63871e1acc4298d9316432c842bb8d629b270e3c0b186b3072204ac29b8d67214242441cc87c912721ee488b91050322426458a4d7184c619226b3ccd70aee2b62683cab31a0e2ad26a8ccd319fe23446af4d398a6e29a24a5c5771a721a9c36488350f6e354456d894b15d535462bb91c11f762b2a69ccab71592234455c4d2f872e0daa683c577154611cc5524ccd87320e5c56446b38a7e1aca65ac5790aea2ab2620caa90aee31024a1c94311e12e3676881471e891ace29d853509121acc27b838f0db24d549ae85992b0205e434c801b0b964adc4a39113011e1392593c577156929c62bb8aea947333cc2bc8aea938f15dc55849c5938a2c142bb8d3e938b15e42ba8b1692e315dc5c6494387325582497c5791685244e55a857718b523c6aad85790aea2b8a40fcfab1f1e3e9440f8f2491cb0e648b048d19e6252c2464cc55155e07346154887962215e469c485389ee1b6436b85972506221c42948af8d560e7c42286c90af620d49a087b7115d23164628acf021e2742462c111021628c2236c397061211b477242b785760adc81a48c38db23ccca7148878c7e159a42ac183291d214e27b85971c8a1ae437c8fcf0372560241fcc1b185244dc62d4839996a341a418c59f273d20a608b811900650f960d683e4903b073c3b148098d3e3f72246c48d2abd200e1c78f90900306748d447f380ee53fa378c0e30de11fae25592248647169419147e38ba254123ecc0c526651f1e01b94f28ba71af42e947c1830627123dfc0731cb11ec603d951a852707ec149421988c20862263c4c729510176352805c8f1f0e44a6347878e0e39a23c0c05122550f9615f920687b70f6c1f2477d8d1e394a3bac2cf04a91d8ea478761a3a644b23afc5db0c690fde38083f68eb71ab4489475787023f9c919475585a23a8a3a9c79505191d4615e82448417092c105474b8ca6205c7b447418b82177239fd3a50d8d1c5e2e489b48e271a8c363883d0fa6502a388c3c11f5d1c36315890a8df703b420c8983106a21d441946f3842e4fea378c4c309c91bae3988158869b0d340a0459d8b3a15ac2b381b90d1e1bea36fc6df01821674a7746df8b36199c7cc433f85c60cfa341c6612625197632686470c9f0b34336464180ee46d2310c0532ad5187606f81ea8c3309d41054615875a198476c452d8a16516a1a4c34906960b3c29646079fa605247a844d383ea134a2f4c57b10f50fde1fb86f88b7b44f4a3445a98aee2a522cace7d0c920e5419a45878b2e14ae27b93548a4f010c2119311010d132e10b880b226654f42ef44bd8b8219ec4628648890f04ec242c69326b911ce1cc912d108a20f42d4847289030e64237884488e71f4ca47446d8f62212442791330f6e1f4c236910488df15ec2d4934102c624e2236d48f1d7e528a234c35b0a860d6222ac3512271114600a8fbf21a22632225c19d03a51126085810f15bd111e181941e883713c424895130a19103e06f8f66881b172c09d832d026f251c0268295026d0fe6306911a87ef1c041fc83f729961bda202c70713510fd61cb839f19cd0fce23186ea87e317e42558edc87d30974157917487cf03dc0d7817a87c3194437043cb8c9a126415343a38d0a47c21b3c03104ee0b343a443438bb204ea19fc6531b263a3a19bc271071e0a9a192c6c705d247aa17ec43f0a1909961918c4b067e0c8c17e82650d4e325c7488b810d4a353419286a10df61b0c1b1834326c6148c478833686870c8c17e82650d4e325c7488cf5067e29845c082e90616333458383418392042c7a0433f864619f436588352266312c18d8537160e04446974337aa1e352a192c323064a2e0219ac26306d10c9619182fd04ca1a9c64b8e9119ea0e5417483ea86470bf4132923885fb1a8c17e42658d46099417ecd510d460bf4629432185c651fa17ec6a30d9620d489985311a6e3b9c0888b0e85974ea433942c18a66417214cc4dd0b7d09fe2bc8ae084d315e457742658d4a19846a685311a6615e4585424f805e007c08d424984862bec0858c3e848704340878aaa847b020426393b280c7018c7438e7904f63a0211dc4df094908cea348648840b17442e5863284071a6c35a8705121640dc1a483f7089251ba100c0e321d1076e18094ce83ab19444d740f185d203c20b7d4f72382099c3af816e837f0e749374181a3960a84328892e82d709c4326415b928e10bc0a9c0330bb209d409dc4910c9904de04980dd222504aeaab85790aee34f2093c03309ea4ff2080c0dd0125028625681ad100d027616993b68133) (q (ReplayFast.packedGroup 6 0x5c011862d11960bec1138e8127cd3a6e2e192d49d17016402b8f6e9d13016c02c85d10cc23e1a743d41b0d264d52740c9690a7e56821f0c05b00b20f847ca4e7989e2433244dc69907024f3a0e3c1c7113642f239bc6950d221a5c31393af0e6d39d61848303181539ce368901a9cd319847524e63887a3a6a72fc5cf03f217c25facbf52129391603e8f2a8faf010c23083ff080e1f5c21241bd9c8a04ca006d58f001a06f272cc07300f2398a72ac4a909b2475c0444e5389ea1432727c3ff1c9d39469b894c09c9f12e48c94b6d8d3213f627f84fd00652cde59b82e516d9391625c963c9c8305ac26493349c7f01341134e3d85aa561a71dc15d1c73142c08f426783ea0ad41334e378f8252ec0334e358bb209bc3244e3382ee13fc0834e3180ea493a717c1b906fa5602716c4651ca9227e05480bd09c9220644f888115b538ae2e182150bc138a61c683829c4f06840d58f449c4b40ec5a78213042a2e9a711c6f729961be2033c039019a052c0334d9380ee0ab48ca4d6381c613926afcef324963a5a6a8c271135d3126250823109390d5e10a83571fc911b6248931285831064273424388da090c1608c49217134fe73584350c7534f617483409893090c2368c489a7318ec968417f984e2a940b48c12820b05fc0be8f7d020a00bc05e845d0a5d341e0dd817c989314d482e4c47a9324b9a160cc47058221c46244d01962215cc6a54ceb886a4b42666c67d27e5332ea418cc2998f06cca844c4788da090c85b42c1848611b416090b693b751b401985d912cd0b06121846d07220b04854481daa1e2d92160c24308da0b0440e496f839a501240ec243103a14dc236905c903b31244b7846d0dae276c6638ccb103a15bc55f8aef161e1b2c360883b1d121c746234ccb998e276c236856f13b1331e2bb89db848611b46638a610ae6276a663c2431e5204240858afd09de1434663843d1621331e1218c4902160c0c7bb82151505328e566810b145d3126236838f189125be1c7896f08da3126121948a92df090c236839112de42a2623c3952a052c8621a832c92df0c241cb90cb1e6e25bc41a883d028a067476387b70fa6460c1b583d10eda060c75f80d325a512062408ab4962f15cc6344b0599222b8e2bc8ac295b330242b98aa095a70ba48f347618ec20f4a567c57116192b1e4e68573142d1a863508ab495532aa42bc8571161d2aa669b8573160916662cc89cc94e32a8c2b98c1884ff15c413f4a6b8cca4c4a52ccf6918592916570857919d11ace35985790ae633a24f0c57318e924e6361835a848714f412148d198022adc0888c66918b308456d8111199522be02a85ed24f5227e440921c8f3f034c176879f03ad22066668aeb073e2ae241fc0c51cbd09261248a590222285a350c57318a50da630292e4848711b41c7853b0a621a8412183690532220441f89d90ae2275a440cb0d0ae22c0a41fd5530d461b2441a9133220a2344440855d04910da612186a10a7614c4236838f06d220fc50b8571142920fe0e4883f113e15c460c489f839215cc3b18c50907f311c3b18c1686d30da40e4810b278e554a1b4c36908de044446288d102d229621b4c57914be3e2451842438d4214c429d846d071e1b5c12183690af220fc1ca92db0ae634da41fc83f14b2297c51881690f923dcc3dc483f8392042c41f85731a6920fe1e987cb0f9a44cc41b934a86d315e46248c47142a1ae42c786f903920a8e1ca8e72848714c4236824305332aac2b88aa8848714ec29c88950d4214c4236838f0dae090c5828acf1606275c44f86b90b1e1bd437c830305a60e5443882990d9220d441e91330f6e1f4c18c836907a60f441068263038a051416a85bf12de0a8c2618abd01ba0f0c0604299872a0b4c44f86a7157a0f0c73981c50531090e2d28571161a276456882650486235a350c5310a7611b41c783910d421acc29886d7107e15e46748a4119e632bc08586b90b1e1be41818169220a0e548d2483f8a6220fa350c391071e1a8241fcc270ae23092350c6a10d672b842b88ade8d4315e45208c25195e33c40858f8888db4d7c23645998af22852240c579189111be237951d021a042c623446f94be277c0888a1e88db0e441c786b30b321b04240846d08de1a8441f857708e63eec55b483f8d4211bc1c8838f0d661664360848108da20fc457857715711a862378391071e1acc2cc86c1090211b435e89390d4234046598f1518ed24e62378391071e1acc2cc86c1090211b435e8a6a8d431a845228ad28d435104ac286a118d63dd429b8a348d431a8488293c70f46061c82046a18322062c49c446f87220e3c35985990d82120423686a110a611bc62d8b1719b234146529441072e471c0c88f3688df0e441c7885314e20e441c7855b0d66214c2cc86a10d821204236846f0aee333456d494ba93e3082237cb2714e215dc56d8ac90606235c4a58f371d7e25ba236c853164211b462c8b151a06328c7ba8d3888db423484f855b0aee11b42378ad889031acc1c8838f09022782559cc132382300a240c853138a2acc2bb812b0aea2b3c2408ade956715dc6834a6b98ae306c78a8c0a93c30e3c4f08cc715a527862cc86c1071e1acc42986bd138a27842bc8b15148b2c4c5608f9f150527862cc86c10d660e3c42986bd138a34f469d8c8f1f3e) (ReplayFast.packedGroup 6 0x541fb4757802a1d5a11ec0150479214600a88509a330054a004d15802a3f7a09ac0150269027600a809c824f00540934d0b802a5562136c01504d92bc600a94849427005492349b7802a4d1a4d9c0151ead265e00a94ee931b0054a69498b802a498a4c4c01529b5261e00a94c893030054a65497f802a524a4bdc01529390eae00a83aa89bb005426e4979802a51b24bbc0151f6925a600a923292ab0054812494f802a4ed249cc015274d24d600a8efa92630054994491d802a497a46bc01521d5230600a9260818300540604033802a00ca27ac01509e913fe27f88c11197235c68548c18a76140c27fc4ff1182232a27fc4ff119d22660e6829c89ff226437e869b00ba4cfc2bc82692af62a9c2c684ff05ca3f147f7839525522aea488c111021a284a486c1c907ad23f62eb9388918314ec44cc8cf113215e456e489980ba4b6c1df83bd072a163c46086ff00ba3fbc00a857911322aec26e90630b7d239e2c6935491af15dc57648d38392042c7f948cf8af215d457848cb8aea338a02ec58700b923062bc8af6912b30d4a878b7290f34314697848784c6058c243486f8a424f3a435c5d12989017602e82690a764f7c68545958cc21652134c57104d1219ea088bdc80bb0174281cd0d1a2230c4a878b7080bb21ac43385711a36017468c86610aea21ba02ec50300b921be91c8d148a07140c076405d98660c0c02e486b8ae2345a433c5711975215e217843f02a5213613890a702d51e9e21e840c8e1f110c755850c82b700540ad843f128d1b46368837f26b91b46248813b0c96174495746cda6aa1a4c3184377802a553c2e586db06ee103231fc825260118c6248813b25fa15aa1bbc13b088209d41bb8b6c8bff005427e908500650a8e2c686930d1a159c31f82a289ff2a9c10b8af282a700549ae817702a50f8634c8345802a49c2165c66112b50a8e2c6937e825b0ba41654129877a19a437b411584c6075205cc661132d029e248805ba6aa15ac27f817880b30cbc8cd4057819e04b200ac0570a76005202bc0150a6a029a010c46320ad005e1ff8422802b005c00a85330546234a00bd46b002b04a47df8115002a04a400b89350d4e22540ed8f26802f04a408a8021002a005c02d805709de4d942bd8059072a0ec4422898c80b3045400a81290d8217fc4aa80570042016c29880b909de4d9402c8345069e0bfc34a8f2707c223f42b7898087c315ec2778015025226341f088e9212e44bc10689870212143475d85f0804300540a1897f0d8217fc4aa855900424b6c4c68f270d4602de08788d68043005400b839507622634422857b016e008208ac12910d614f408a81290a6e21aa2ffc01700b2015c18583a7069d04a62998539022b02e42ba8878816f016c02b8ffa816b1a7c93a40a7802a016c02b86cd10ce15ec29f852f12fe13dc010c5711301005e010801723b6016409480b7014e0bec08a80170042232c02b82e906c602d47e58631136502d600b80b5014e078a08ac021002e04544354557a2d61c8c8b64451895611320b0c07900ea3cb2094c015119e04a429f88e682530084361801706c5008e40591332a7a3a5200bc54102c20054465805b00b2015c4678f27002e08544c380230d7e172431482e90ca204a41ca9519061625541cc8e89131904a616588ca804700840b083551f7e00544678f27002e18ec00a8215130e0834465805900ae097c2f881290d2a1a344c4834f0d4a442a00bc02102c23c9c1aa8fbf002a233c18f801700461b443d3898913061a9441a883b101644cc4098319238619fc17f8305060e2554753898d0aae39ac110870f0bfe1144300470f8ca23542228c0151d4e262402c85fb08a20e549074557802a233c793885700b6016402b80170046261c1138e2b205e40447a7803d07fe155c387874f136d1e9e00a86bf27b2543c4c346d1919600840b08f2706aa3efc00a88cf0c760ba435f8f7700b2015c17f867d27b5058600a854102c2262c36880b7014e016446787a705f640fa3d3c015126a1b447938301119e232c00b8023041a089c801884d0f4626243d686ad046e50fc193898d072a1abc37e8fc528064cda368c6d10041025604a806883d71bfc9ca41619272008601087a702c207ac43741618a8205823d3c2a302c1155e2fd86e0854714e448e402182860584010801703d6048429c88c083d714cc0b0c90d02c2008400b81eb12fe155c09041eb91963c9c0f58fbf002a14c429b93f105461e9c49a490d83d63efc46581c5002a0a8c48689348547016402b82a30689243679387a7a19620f43e98fe907ae083416a890c8aaf14f448e416180ae058474f886a83d714fc0f5854310d507ae00a85571222232c0f586b500ae01641a582ff002a155c4678345072a02dc05382fb121a0ba41068f5b02921e9a2abc5570aa22302486c059291107ae29f890d03d618ac05b80a705f6016400b8023044e5222318c53527fd07ae486853f0c6e02dc05382fb119602d42a1853b10d602e495e86cd03d615ec9ee8f5d0c61243629f80b7016a44441e480151d1624d2465c969119614fc4bc48cb921a3a744bb8e81016e029c02c805711960bec4c193e5106a20cc1069133219e470c4a78ea312620d1475383951e5e25ea751d00312193a7674e8e81016e029c02c88cb05f6519a74ec0b7014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4419d40ef8d8603ba3a5c6a90e953afe22f953092ab17344aa491b8c5a246a426c38f109920c635c883087871bfc1e145cd8b9a3afa72cc0751cb13cae27993fc86a70dfca66420386a6080a1f4c0cf07d1342e03d8d0a8b0b069c2c243f188ca0fc21f9c03d07e5076e35381da9e4f034caf5405f8342017a301c25b0c05056e42f815a942755e45094f25819e4842767c2bd1d9d09b6ab3826c931749144c549dd95ca27740e78b109e3b3c745564a299452042c5614d1988b6513a4a9c9531a313c6e2b7857716113c1678285790ae22afa782cc8d0ae62af273ecac30ae6326247dc83d0fa620ec38e82e511f64c025d9ca8d0aee2eca49cc2e523cd0ef61df83bd1271261e5d785791519167e73e859f130d3c0e48d92c525713bfe59682e516c934ee084936e96032c042ba857916252c0669d857716013bee650857715853b4692d93a08adb1a9c3528ca68ad705d42b6856b0d2e529a2b6c1750ad91cde345873682ff05fc5594ecb8af22b12719c3131c65323e7658c8f0aee2af248dc6bd1235221eaaa888696f73b44ac18b7a86d71b0c1b54e538376394a778c5c91c51225634f88949dd71a8c3714ee98d3a49d2773d2db0b1e1e1c4c34ee396b63fa45a74ed18af215d45414d1989ee3462765c579206105ce27e81730ad92216353830111093afe21885ee84a34f541284e8b811e128265ac98903c20e441fd4c41996a310271ec1ff0a460d3a714c43d0bdd367627e85668bd717ac728425184a20b0c15043d987b24a82696c579151134a634e85cb28c5349e60d8399185108ce9ea82329a4b25e44b34d238d2a4eac2f843c38d760f0c2c986f8844b00c400f82248a5f13bc29749c39386192a690d0b11689347e05480ad0b45345e8c895e699c71a7c278869899470f0406043b980960aa21dbc3b70772030219dc697067614ba643c243054d02362508567011a13f2642c2a11c7e0a92632c94d099e3a4261dc20d215930de2bc857116112dde8e1937923cd24f612594b687ef0ec41fb476181ea0d2a30ac38f1ebd16de2bb8c34875313e468c436b8b6e0ea43b0836b01de2ddc34f893d0aee101430a4b77927a15e4abd9121186124f655391211525233e61885711865232e2b88bdc8eaf233c46543a980ba16dc75f876101de0dac41d871d16ee1d5c1d48af5080a15dc690475784e24df41c6895b127a19443318665257e19cc1d5848f05aa38a43ab925496ef20ec38e88351016194c9ba8e3d0ce50ea6138838d0d161a1c1c18e41266a0ea433647618b6e30dc64283010d46471c5798d9d0a62347a2dbc05d16ee34a21b5c0ef06d630ec8968835226616dc56e8c23124a077c66f8a3f0aee152467145b7a25a20f43e988330f5a433c41a9133073a3e747728ead0ec20f4432884bb0b6e06847f4911f24f2064444b90829877017457c8c3d060215e46518d128b6f16dc75e8b988b6f256c61c436b80ba03bc6458c85126e2dd460291211d3a3a045d6836b003602440ad436b8d3e24dc1b5933f21a216dc1ca826c96eb2aec2f4c57918fd0dae328865312b6321a134c5770bd103be13480ef1a4e322402e8d2d187633046328d1b02de1e8c5ba416f873e433c8d191290af605bc1b54c658ade17a62988d2282df058c43d40ef84d201740b785e918ca0c24651839f108a15ec75f88350f6e0dac0b1887b22660c24077857303160c6c6194ca38d4e2be461e91c70aee042c692854914ad31960b7805d1916301455d8f891d3a042c2a48a248bd301746948c85186e0e7c8bb884502c617a468b416f98ca30543538301238e3a2c2a48ca281df0e7c18486a71d7e053442288351066196c2bd87b70f5a53dc8e08329064e058c0d380ef03ea05ba5bbcc3d2a1e2dda0b7c87b108a0dac2ae8c33224205ba695c1871e6d162e328942284d309a46608c8900ba34b41cf86ab1a223b2c68d8d2b0f7a162a765c5711a2109a602e8ec304d2344c63f8aed18620e7c8bb818b1f11343e08891c684d3343c13444878f6e470424394f69a57213c3718f2f0ca211b4695458ba382058c2ba858b1a45343e7618ecb225a20d43db8ed118fe53dc78a82631a1e3b7e2e8813a9da33b441cf90d10ca23c542bc846d15e93b462bc8aba9d970174764cd130af22be2761ccb90af22b3268bcfd71a2d332e1348ccb15d93afe363912d0d4e322a75ec2e52815332e2bc85731a1132b6331866501810fd66658c7119960fd46564ebb8cc63f0426293129997332c1cb94831915104e20990f496eb3f945ba46fb8b861a9437d4eab84c604ea1fbc6bb06a20fda753c2d50e1522562778d1889ff072414e405d80ba14d427f8ea51d4e22542bb8d22912b15dc44a4ea795ee2a9ca878a7c9d4b2bcc68fc5771a3d3a8e26895109d3b2aec2bb8c829d172b342bb8cbc820f041c17e80329d032aec2b98c809c572b342b98cba97bf1b5c37b4b418b3e0302595cb41042e2caa47ec4910d05185661a941117bd140eab188fc89ff14c402ec50309fe01741d695691c560d4c7408d0d18622dc463f821506024fec30a8d0e9d13244480e45038a063a06467805d281213fa729c56102f60c4c8f14015802a394a722c0151c892db600a8b6c89fb005427e4e51802a39424edc01513b51e0600a87809c4700547114829802a20a2715c0151e351b7e00a86de87ef) (ReplayFast.packedGroup 6 0x44b441a91331e0a0a647a48c3681df44b441a913301de17447ee8a8f0ae615e487a8bbf182e50440ef89fe982f305c8798c18a1eb3024a08898721e62ec2604cc09180e43ce2788c4e951f43d45df8a8e9fbb1c1c1c6840529f61a2465a8c4fa8364d543289460951f2a3c8908aa2977f44b441a87b7029a53dc3288d7081df44b441a87b72266442487985730af2442c077911f2822077c0c591c113ff2efc2a489fe81df44b4419911101de313c0b78c1e81df176c7ee854501dd44466228f15182d442e8968833219e303ca088bb7130e1bec5d44c0f9812301c6078f6909e25522884c7070dba0e3420294fb0d0e312465accb5053143ce87a85db22125044879510995623c5455150f5951a448455050f3951a2a2c3a38fe8a1d709c44ad866507911866106940c86230c4430c50e9906a20f489987b70fa62152861c2632185439e4278f9c9f5f0c2c81045918dfe1642651c243072516461e186bb0cd61bd47d78591194540864ca90210e15430e32891ca95e31744578489995622e8c44c8c56a1070b2c1e250299fd20c04a14933928160e74772910f0cb206ac8418f369fbb44b441d871d10262c462e180ed231a118477e4a6794ce3152160c2c12051299e5338b1103be3282716ce5b1e0132d6a08858c8c33176430c449389e2124a057c01b015d236e12e8e2c8417175410546d18bae3f72083cf2b020d0d4e1bc835286ef029465a408d814a02320b9c69d06ed02be05781728bff236c2ff46cd8da21b32716c4ab1c59342e06d8d0a9f331c047ef4ec58d723e62401c27110063b1285ec69f247542b6180830316a1429e3309238a14719840f550a18af22dfa84fd50f16b62a2482d8b7ea1331a7c8f850978cfa2094899919ca12b370c12d8dd89b3b0b4c1fd497f92fe367272ac13d069132de0658e54949732dc6178a4b29b22baa846c11115b9395e72b834e936f092c1a74433888610cc4db420b861a082a123c2471f6942160a69065822a53da831cc21183e3ab4609505b8d4e343a82bc59725611d4e3a987a8a0ab1af4a71405b8922506c0b5865d099e02f402d5041871e09c41e5503baa9620fa3cfc2b1079e1e7a0ddc1bb018126ce35e89b2a06f08447f450318af22a5a805ca93175a24945cc4c498922506c32e900b09863122817c32d1cd61b0c23d863a9caf4f5498c4bd7951215cc5c341c7838e11fc02e4b3784de0f2a45ccbd7166d018e057807f014a02c40598e5700f6018a291c6bb28be148c1a7406380c640fc45c50258cc226ba80ec6bb069e146437c4fe3a2923efe8bf82669f734dcc7f1864a97af0ba45eb428785c60a1a7d0c27301813c6e21880f28cd719a433380c087671c041d9866a9d531a9c1848fb897af0b8c5eb49e993d23fc269fcd3f0659094e1298fbf1cbd10e6735832d087218ea61bcc370ae615e45bc4e4385c61cfa680cf1b1a01340e1748fa0878b1bfc33091cb017207ac13583c4962b1374250438984e20e22574cb1b0aee35722f9c4410be5164e754805c878b164c1e246e78d1a1b9c323452389f6148c8dc86f8837305f40dc81bb0df117e601d85f8952b17049a44367868a0d9c0194a078b8618024e5c41909a2444a2c6c58d0af215cc5f148e788fa11ec8894631940e15cc4e5458d952a15c454b42a38b1a0a8c47386311c8529266818a49039e2c521c4c3891fe60262524ca491a062ba2534c9df0aee29a280cd48f27ea1f2c32887b7286a26ba80ac57b0ca23a1a808c5d10c923b4c31243c987060f247f9c38303720e2208ec50b023916be9b9928b0c8d070e2d785b9038613727d5cff313bd047608e8faa90f7525428c887a9fa302fc7e84f878d2e3e1a807c5d706cf0d9c7ee500b815602b43364acf959e34d42b98b02a00b55fca2c8399073a319a7fdc64d059a191a681c1cb0392340a4ebc57513ad3fce53481cd1491270e22e8fe326e602fc4e14493805e124a7f3c60d0c913f7e35c866727d1124e24993169fbb123c3264fdb891e4aca757ceaf06893aa63198f8e90a31af44288628971b2e340a581491d513f5e2e883a89f9b529431343a99eaa0ea40194fcb8ba220227e2c02f08893f0625f84e49f7f466c1fc89ae9d1b587c91580c51d193eee823846520953ed60078648859b0b3413b4fab80a6111208ec02f003e04727d2c0ab017607927cdd21f03c90086010846708ca4152010c02120b53e4e01c803700053e4606681d69f1f42ac23290a29f0f1a5420b4acf8af22b3a692c081093d30fea48834a936f26dc6924805900a1b1a14cc2990af215cc61f4c37950215c453f4aff986e34c42b98afe96272c4c2b98d4c9f072a0c2b98b809eeb0c2c246897890ab52c442a91049ee708341454ac1958215cc64b4d3b9a7644327b7d57710e626d408b8119136d3d9e439843d2a9a087c00a4f5f989a15cc5574f5d841a3fa2781c62d1e05343e1808d0e9eaf0e5c8e44f4f872e34bc0c18f368b6f16dc5534f4d84c653da7a4c21520053d1e085825f06393d162e488089e8311d423d90712a8641ba799c73b29e13cc68aa8b649e5b11f431e4f1f8af23092224cf4d08922902616c2371859390e3478e4296532ca4abe8213172d3a26158907a9a4f03d49dc4b419a4e316a2d0c5a1168124464888e89154d3c7680a8f1c99ff064414e49dd93ba3f6c78f8cfe8677)) (q (ReplayFast.packedGroup 6 0x61c05a940d041a0ad41de857317610ef61c78271066e024404786d100f625a44c58ff3077a19ac245864a856b504415183ab176502d6546838f075603bc05a8f04830f05fc0468165030e0ad425e857301de3c1463483c50df6326a25ec58702c90ad60468ab7097a03bc78283c5056912f61518491191e1a0c15ac6fb1589061e046817f282205941c98a8d0af22ebc05a8bb282ff05942c38ad882cb02340b2817f0d4e1b1c41a9133030e504415a8fe9041a123454f8ac103be39045fc42b5811a05940bf81870d4e02343639411107a1f4c41a91331fd23adc106848d056a077c4928577032225045e88a010a922f32246c38f04e21c2c19b86d100f602444b4898b1fa2342a15ad4110d4e1b1c41e87d310661eb48678b131521061e35386c7107a1f4c41990cf030e0ad4617848d174e0eac350448d8d8e20ec38e883510164c0424690c70ca21244268941b152a127215ac6a70d8e20f43e98833219e157413885790ae60ad4a05839d05aa12f4a86870a8abb1a9c363883d0fa620cc86785790ae60ad4772940b1f3a15ec17286511d0e2e7215acc25184e12442789343189e15ec2e88a58830f2a9455a940b1f3a3ab417286511562256c545417f82ca05fca088187056a2ee41d586cc856b02340b2817f2822061c15a912d106a20f489987d30aba1e2ca068191041a3a9c1eb478b86361b7e18e865985fe0834810455d8ae615e44c38bb121ea124427885670ba215ec60b42b597560eac4f04187811a504455c8a8d15922234138912d281a1b4441e820d0fa6244a0bfcf1118222a8436388330af2433c2b98c090ba2303a0b2c08d0dbe09e40bf81870d4e3adc3638835107a44cc3db87d3056a077c0b28f4f065228f446285770a923362194c1911281059635386c7106a44cc49281df10661eb475b855d02ca33cc52585770a9234120b2c7b72266077c18086a7073e53dc8e092790652099c0b28ed70f1515765168caf0aee152465942b5811a1a9c363883d0fa620cc3d690cf106a1edc7f4820d11020ad42ae82431ff9157656d888f151d0ad635386c71066433c5758acb12ee55720c3c17f0dbe09e47b88187056a157458b86590d9b15cc64f4659a1d244b22aec2b50f6e02344408ab715922afc422855d0f910ad63659133030e20f43e982b50cb243a488294d50216325451585770a92329232cc80b18de15e463384f1090b106c54a8c4e856b1edc8998187011a220455b8ac907a60f4442290d1255a470c06982df034219641078640830f023463e8c6315723e24088810b0aee31cc511854918ed05fe36f8279011a3c443638835106620f43db90cf0f5a1f4c42d817f090a29c48628d2f072e2164184912507a60f440fa82b501a619040c38ab50cb23e72242c49110f23084a1486cd20c505fe6178c13156605fc5df81630909216e0468f110d8e20cc8678c03182230041cc913721a215ec3288e8715b11b7e04686df0d8e20d4419883d22661edc86787ad0fa6216ca088bc912723adc53583d303222c4e54f8883151f3ab48144a6b97b22eec5ea89778ba22efa49ccbb9151a2eac42a8ba890b7023436f86c7107a1f4c41a87b7106624e44bb817f151e29ac697839710b52a3e046888125562a2a4bbc7b712ee21e4535cb951d7a30824bbcc2f154a304c0b78f1e9273300c6088c0112722e4a4b8c16922ed244e19b9021012225a242bccf90df632c20bfc17f185d0f2613883c8909b249457046df8d461a9c5478f10891b5044350448189e2215c88940af8ba20eac4268491091a29ac989813b04de00cc0578cad12ee3a2a046c08d1626120434f91012132244c36f950f12e11b7e2ed8ac921de3fa2240cb1309023f747a4905d09221b7c341841901da2c027eecf4905463e0ea878c369e93023484f4803875a200a240c48118811b7e380839109221b6c4a389ad0d0a1a1c047864d04d61b7a773c7071fbe3b9a589cb131e9202345fc94110b0e1b925fcd41117f215dc54f4f49962602344898e898b0e42da720c54914152c4e2988b132822176ca87940d0e8e15e45964b1398820234240941115820a8c2c64ac197722fac82d8a9e8903023424082a305312a3ea088bb89427035c871484d812210dc4a346cd8ca24c4a349c65112b50eae248816b109a1a4c366418184e22654720937d075503be560857714250236077912d106a44cc0468181216e3d244a2cf830aee42ba372c6150ade15cc54c461597da15dc54b4181811a03bc896883b0e3a20d43db9133079a185413c8391216e543ca06820d128a1b940c0826304e2522c882933103162a0c509c56f157d25168968833219e20ec38e918d1e5e194c7b485a7233206b44a28e888dcb2c4c2bb8ac48c2b2ecc0a6d121216d02368968833219e20d440586a3092202340a684f12686313c2bd85c10dca1b841ca86510c2a4d2420d414d81de44b441a9133191e31047a48b7a811b03bc36e949b092244b441d871d14261744989813b189e194427886e1191e15ec0a695610ce20e342b5827509a202346564a13892203bc8968833219e20d440586a30dba312434985c10bae17649aa857b0dca0e5454785dd0832106c251850d071a012c5094c17a25a20cc8678c0f28223da45db4a8fa25a20cc8678f69160127fe3438c4e81df03bc8f886870e0e0e448698c4f2132) (q (ReplayFast.packedGroup 6 0x24445268aed021630c23a9ca7f1686042c4f644c79c92131c3254585963e15dc2c28d608c630b8c8aa82110ea5161629885791a8d141e6848c3302222bba036cf6118790096283844480271a9474d8982800b12e42fd806d004a004c0029527089d13de03b92c8874f4aec229909d0bf64112190c55f0b0901861c68e6504ea0c2c0308ab11ffe0e9c360834f1efa13dc28c935483c3088c6e181758f0e53b2030ce6504e60c2caba95331ffe0e9c1c681e100c22fe431880c080c305d42e886bf1ffe0c2ca9983a704061b5438386991efa018411690b90d9620ec3c290b7128a0c84372478797ee317c86c8ba483c33994a8581750ba21afc139830b1ffe02a40f086d5219a1a620f0c0ad0152399418595751ffe0e9c1c686db0d3e1a740bd87870b4614e40f084dd158a0fec00584a48f0f1a7c3c3905c82eb124427b8fff02ea1afc18585d11cca09ccaba83a7071a159c34c86d52626541c5fe83fb001623042504bfd931a24c42504bf9a4423cf25fbcb8f18be2ff233ac6c31e3507560ea86748da7172c72841819f1a44120b5c5cb1e6a1a741c783ab04e24cd40b58fdb131625a494d93590302440c87590cd15e11ac635886d297cb172c820832c949751f452587a897bf0b8c11b906722a91d6e1cf875a97b31e341e44bd5872a215a5e9c21516512f46721909726ed203610a92930f26445c406919d0cfe3a52559c2e920bd26de8ab83bb17bd215655988548d1f1a5c34789b690ab2dac1718bd28f7b1f4c3d587bd10a92f2661e91c319852efe1c782711fd92eeea5e8c229767087c10e80328e6f3e4c0344617819a01ba195c2d129ca185c306832b0e6d2eae03c84b123291d7e1578259284d1186230875e9753034c140877f03920bb23afc7330fb646441ff8407084a17dc3af46cd8d9a55f4615821117a52cae5f3903d188525064a08b2a972b355c64e823717092dde02d8c4896530ba45bb4b17a63a42f225ec4350b963e0432e84bd26ad0f261c7869d0756172c6a882711e6a1b444c5896905a64d6488183c9219a50aa589c70726992bae1218d6305512b9e147822295b7439420342478192364a119d3d5048e08ca56cc57714f92b5e07d9396895312a44204acb880e1f8439892ff04261f5a1bec37d27192b263a687df096e56340f440bf817e48d230ec61d01764762562c01b1f8927264e4857913d92b06a2b8f788eeb1dd488d8ed88ec3093c08d89790ec120ae261866c8beb10f42fa4629905618a255bd047096e4132369c62b0da52ace17482e516652ac69ea949107052556a5a8033043e2552551c6c112f239540194443843e110c0794a9d8986197254cc49128e92a561878f4a9523172c62445a7a31a169c7b44a8f89224c5a2e7ca8f0b9e38a2547c5cd1052398a543c4f1150d2a3621e80f2950f1a7c840917294e301540194a6b8ca229662e5941a94971c749bb4a2d83f208ca249c4f10b96338c249870f12f128ae2e88a019da63f9a4f0cb1d13c231824f1c431088225e24f0c1111a89275e31a902293970bd431e9022930f2e2c2bb8a86928308541098b9892730854a9b40e5811e0392462d0b3174516a62d48be50af22a6244ccd212162084c5ce48818aee275a3a4c7491101223628992b49103278c10a89fa84070c2c1d3838d040521e61278f2a90b7174422d848f085e105a42bc30b132919ae35d866a87130e3c1c4478d86160eec4ca478b939215cc4f74749842e4f5a37dc4912226251c7fd801d020116a62ba85a88d9b176c59446a1995a192221bc091086e08ea015c01900561114a6146838e9200ca335c3bb1d4118c665680068b3b123c019459b89223dec38444578ca21922215c48f0856175c22b455d89ee313a25ec48b098612721e2c4bf1ef10b0627a83e0856b056c3c041878e92192413a803282b700c479f411982ee0464080815a82cb43440a2d015108902d643c941b0f7a1944873408d82ca02d40c3808d028a1a9c3638eb728223fa4085820d077a0ad43728cb50a9218c215ac83b0e3a20d440582a3092212f43418419287215dc5fb42679e5613c417e8152828b1a9c36394111fd220d441d820d10161c741de81450dca14c465a4145892212f4341841928722a72046c145030e02d435381650d8e3adc41a810b0f6e161c0468f4f0ae6522caa9854914650236a08808d0ae642a43598bcf078a215a0a2c187016a1a9c0b286c728223fa441a88330f6e1eb42c382b5028a522c82e839710b2431437d95b90e3505160b28187011a504405a86a70d8e20d42c382b5226620cc2d286ff0aba0f140a28ad72aa603b42e182c0828b1a9c36388330f5a20d43db8eb7072e21648628ea91e6e1c6c133814501a61e343b7844a8abb0e4ca7d8cb4856b02345488acb21521acc1e286fb15cd061e05a86a7011a1b1c41e87d302ca0ad40c385870ae642dc14c8c270dfe1a7c99f8b9d053a07242a48a16897b124488989472986134406e86710ca23a1c2ce864b0b363e820c3c2b5016a1a9c04686c7107a1f4c41d871d02ca2a940c382a309220eac3418a8b1132431c4e580ec856b023405a8165056a1a9c36388350f6e12f42b98c19184e0e5c6958d2e897b1a9c36388350f6e0a8c2bb8c1b10f230a215ac0b50d4e02345528aa30d8e20d43db8879030f42dc0bfc531053102d60bf941102ca) (ReplayFast.packedGroup 6 0xdc28a892900a6413c0ac8089201209e413e85ed114a40d20b8c6432069039e0708fd3110e039c1ea904902e20e9a1eac0e32072037473d80e11fa6066c82881d9110e082477080e708e21c9439880ad014a372c20893730ee643ec28892f328ce03e44f587810a6e40245b885790efd05c60708fd3110e030c071903901ba39ec0ec82091dc21ca43b78723015205c415882ad208640d41ea81d1030a3e9c07b93bc87ab038c16f903884131c943988eb881cf411c391874d03b2066c82880dd1cf6038c81c820909622adc82485191ea249f40978fa701ce0f52104c7230fbe1c9c12390351d2e190c82441d981ba39ec01b807301c23f4c0719039015202946e581430c0e052c4248ee101ea147428c85130a3e411c55b904d03421f8c0ec87230e4e1f7c7938247257611348219035208a0ff4446820900a600ca3f1c0e11fa6181c0a1814b1dc21e6628e80f508d714b449441d981c6030c052806b27ca1e041fe82dd22d1066e06e8e7b006e0384061846b03b241343cc8929033601a4290c5190c0d066e3cc90470972076482680e320720acc06e8e7b00e603847e980c30e461484403819b1f4d1e660ec83a78a2a41320ecc46b01c640e4159865101ba39ec01b807301c23f4c06184bb03423c2439e880723221c9c3988769074e24a43f1917503b23b840c78ef505c207420ecc0e11fa6068406e8e7b00e612ec06180e320720acc23590451e121c9c3289191074e24a43f18799014a372c028851d1ea2144428d81d903fe039c019930f04f244fa3f1c0e10c0b147430343a78fb2181c28e83a7208d148639287310e46038c81c82b301ba39ec01b807301c23f4c06185211e4e201c821819d1ea203f4044827d0ac74efc81a452181c6037473d80e11fa622ec3928731015a02a405580a51b9612e425a9047209210442b184dd09c23ae468f937321f63b8429087e30c0a03ec3c048bb8e4a1cc481c888182b24022112c03728ca17b44408225115309e4044479980e6201c3cc873d0e6200dc81c93e520122ea48ba446b81c23f4c23588878342067482688518a323d42235c46b208e12e407190390566194406e8e7b006e01cc0708fd3018602a4784873d0e4e1cc4428917500ce050c30388491dc204f4296485188ee037473d80e11fa6038c81c80a528ca4f942f68055110200bc42886369103188475c8ee088d7038c81c82b301ba39ec01b807301c23f4c06180ad014a372c235840921f6145428e8511209a3d4430384bb034245d40ec93e501ce07fc5384853a0963eec23392e5208921267e98607029649fc77047579cbe4b12386cd850db51bee328873e8b770b842dd86728dc70844a55430785c2084441a830710791b3e1ca87a91db21c7432893768b531ab41ce8653235513aea878b60890f39841bac5ad23c906fe106930882ef1ad4a23412b825619441ba89c520ba194c2368b00825705dc2758887011a04ac1ba89c520ba323c2439561075616a480088f11f3a213c3e98375138a05dc64781bf16f5121e355839f090d13ae0bb8c8f06ea2714355905d0d3a13ac367812b0e0a26a4ab0839f0df6121e371848710911bee535905c8d9f41745358375138a05dc64786fb073e5584367905d283a15ec2ffcff7081a172c09d8275088217fa37dc177191e0dd44e286ab20ba1b3c89490150dc51b3e0bb8c8f10961abe41b90ca89d70dd44e28177191e4174478839d09d604ac8448a5889d723c45bd8177191e31041ba89c5073a2acc8b086fa86eb31045bd8177191e41741808375110e261447e8b0086eb05dc6478b7b20ba1a7436786db06ea23c41c885a917be2c043308a5886eb1a7482e8177191e2dec36786db079a13ac09586af06e91bee106930916011b3e5bd8177191e417438086fd11e204ac275c2e90d4e13aa1bac6d71946165c1ba453f881a172c09d826f26c2110427e44eb94d61cfa0bbd05d16f605dc443869d2ada172c29f843109d514fe206905c89d711044bd417782ee04aca878c4082ef14fc34d81130d9e242c0bb89c520ba2dec47882e9110e310410a8b292ac20eac19fc22305ea408a0bbcb7b0d36417429f86db0dfa271445488f12ada1b3c2e684eb160245841ca894318820c2c1c2833f02ee25542d444eb8d6a1a6c27585c913c64b8a367c69b0d9e14fe62087570a7e2c0437d833f16f516ee10882e10b750cfe10882e1067e221c38685bb904a20b4183c79122661f4c146919d063a49bc8f483070296067c45d85750b750cfe1708e8f2a1e0cfc095939313891c3682e8a6b26011bee29f88f107220e3462095610df62dec18185a9160241748ce87a9101e3a3c54888868df723c41c6885320b914fe29f88f107220e3462086fb2a16271237dd5610b521bec443870d025623a41088b7a8df755842d4905d042e470c3d4880f16f623dc2ef84190b821bea29fc53f0eaf090c2d4453f96f609e41e683931102221c111853f0aea3104a87812b04220b8413c83cd0d7e132c3c187cb28fe0f4411683951d420d5408f8f2905ea3b5229fc6bf04f20f341c988810eae14fa440c279079a0e4c18586d920ba17244b147579882221ca87812b0aee0b8426587830f9651fc1e8890d045a0e5452d83551d4114fe1858afd18821b6482e89630b92221ca878b030a8614fc44080650ead24461da95088f0f)))) (q (q (ReplayFast.packedGroup 6 0x3ac947408980be1ccc05480ab015a24c473d80370186022202fc1791dc202a405580ad126239ec006904d01ce464439387d9028e3d4428e904702e23a5c02f4179815202ac05689311cf600dc06f80d9001a413400086910d2e039c071904b014a372c07c83e71f4e069c0bc822503fa1e041fe829328ce089c11085db0bda09e482292ff26221092149c001044a07f405480ab015a24c473d8073006e037c81c80e32096003482684ad01ce1f1c746872505620ab43989043206a0dec13b82791035089605480ab015a24c473d80df2072039c9f29009020f041c3e3417981be40e405480ab015a24c473d80e701c6412c028805327ca402482287c7050247cc97f40d9801a000434b856901c6412c006904d095a000405481031c5e05e48218381061606b481a82251cf6036c06c90391fa61fcc2d583cf0ede3e440a18848844b00047179043020602a40bc8381056e40d4006904d035a038c82584ad01860f5481c80df1fa616ac14995e7044a411a1eac001020602a40bc8381206a38bc82182b7001a41340d6827d01c6412c006904d095a030c01b871886d314747a8405f80be412216bc0010d2a1a4434b80ab1b9609e413e82d6801b038c825800d208a0f54a9087230fbe1fac1b443d58a32003482280e32096145482387eb0fc21cc401e83ff07e202b405480ab0c0e24c428b8e7a801b038c825800d09560da628a904685af226c81a400d8002038c825800d0a2a14648238f5105ae3c3487b927d1c5e3e9a16bc1430002051c77080f90a59003682180a5015a02ac16b8fd3129e40e415883691cf600dc039800101ce030c28a8519208e3d440d4800d0e8a48ac0a387e927ca3b8474b81fd01f2345482442d781c60b5c825436981c6412c06c8fd305af14541b49046804b02647d3400187aa39ec071904b05ae411c00080e7015a02a405580a51b96104c7e985b3129e413c2418511208a11ec01285ed209201742d1855b1abd14467e980e3209612ac07380c30a221f1c28b85130e65145e05280ad0156253c81c82e31035144e8c887ea8a2300dc392872d0e621fec043857709b1120e81c90090a3e041e8f98158804b102c23d85b300aa17b482c862100ba00943b585190a2e041a209c0e306d2412a1eac0e32096000416b904701b23f4c1b4c519241a3d4216bc515000302b46e5800102e2411c827824788ea146c288841282e341340b89049015202ac05680e3209616ac7e989311cf6037c81c824704fa0f52123c0a9015602b4071904b0b563f4c4988e7b01be40e425680e710361ccc8c88727082a147c3f58453208a17dc2f6847b0c6d05c6071904b0b563f4c06f9039015202ac05689311cf612b4073840302e255c440d417181ce120c3f8872705c61f1a000c0e32096413425680e70002411c1b48e7b0a263f4c06f9039006e017c8248247196e0b5c787405f81be40e402f80e3209612b407380c309b21fdc398881b04fa05c2289c0e3209612b407380c30a2608960e280e701c6412c8c887270fb2050c303814b1dc203d43f582098a5a411202fd051044a40e406f805f01c6412c25680e70186195c10485138ff21362104c0e72322572a02fcfd300e6038c82584ad01ce030c02f820886d30004823904d06d24124071904b209a17e428990448bf312a43fb87ef0801144e824840301b23f4c0d080db2072038c82584ad01ce030c289903522ce364a289c04f2092036c071904b0a26147c14a88a50bda51d228fd3e50bf24022289c40301c6412c25680e71db90f56337851286d3038c82584ad01ce030c26c80d91fa6038c82584ad01ce1fe43fa91910a3e39b402f4001a09a00041b4904907aa39ec28fc0db0a3d0f5682683d50001147e28f903887ab0da4824851f2072037c1ea451f85660ab4289c17120a10f56071904b095a039c06183d50e761cb21eac0e70a250da6071904b095a039c1b487f90fee1c9c3f783d52072036c06f8e7b0a2718143ec43d585660f5220ad4650f8d0f56827905101c6412c12b840120890006071904b209a12b41498e7b01b20da47e980e32096039c061860500010da607380e32096030c26c40018ff21fd4393805f000201a2149c0e32096413425680e7018601cc28e8f510356438a123c037207201cc071904b095a039c06180ab196e1364787827904fa1fd49f290351c6202849d68fa706fe410a104c7f509b1066e81c866f20a1039e82780e701c602b40cd860b10a5066e07380e32096030c0568dcb03364134104904525ca0da4307851d1ea206ac123903901b6037c73d8fd30c0e16ac1498ee10a1603ecacd4293831e457c7634247a0a20896071866f20950826071846720950766337903883371454073cfbb01c7030c6e580e301ba038481c8e7b1fa601cc01b81d901ce06d4034883f2012117c44394650336411c494822505261cc481a8495055a4124258873c8337066c82880e32072037473d81d901ce20fca328037018601a40708fd3110e117c0da90091b9614543058773209a147428d93730c760ff420a8f51209214d42a184b315ae120c7708ed70fe1039e0cd905101c23f4c06e8e7b01c640e406187230e4a1c9c3ea873101ce117c44382091dc20f548268247209e182c3b9937307fa41242598482848f00dc4948ab700a6091c8279035110217b445488a487ab) (q (ReplayFast.packedGroup 6 0x5c770845f010f146474b809f1ea1004600880d9074d004604c8e7b010e3f4c00b8ee1031e00448228047001a028206cc0871fa6026473d80171dc2063c01f80250e9e1cc408e409fa1f23b1a043c0871cf6026624b904b0022411400680990e46548204cc011208a1f7c3a687eb0132411a043c08300e6005c770800d0002031404381891f4e027c26284110a2a1474722904d1ea20aac07481ab22b212ec82881a3209d027e0089045002e3b84006904712521cdc39187df0e9a4aec04f8ab706ba2142043c0c5002e3b840089045008e003404380a19252038a043c0171dc200448228047010d004624c80111cf50276a9a8068807f412c06580171dc200fc006939901c61ccc7dd918301331454012904c810f145482680252a4a1d3a012c0171dc2003428e80e68023005c770800d0022009428a851d209a3d440d5835d21ee1ca43ec40118022125482540118196026400b8ee1007e003403487250e6202747e980111f4e0624043409d802e3b840c780d88023411c04c80cb001a005c770803f00d212ac39187df089a00440978f51036e14648268073010200040b884c90182027415580a1208505c600680171dc200fc06580690e4601cc828817120860afc0504171a59a0762097c00d1e1a43dc04080171dc20004906952303d23f4c821904d047a235c162819a813313447dd40258a2a413401284c5092a12648258e7b019612b409280991ea1049603980171dc2003400080e9035645641ae82ab0e9e39143988eb91fa5009600b8ee1007200347d384950932412c04c8e7b01963d440c48025010d047600b8ee1092e3ae473d40e79d6a3d4202fd521243612a200bc0170a7a017a071c7d9018a4b5a06cc0d5001a00dc96c4025a63649f200bc12b0a6614dc012904b0a1641142338501001a294401e95210e461c943a68771002e108c21490470022176c02e851514ae1474826857f025e3d42044c28120750096280800d0a16411401e8537004a02248238929002e1f7439687d900d239ec06792fb2071022623883c4804b41140008fd3019a00940448fc112510226066803d001a01a439187250e9a1dc400b8423208e004428e88211ea1009601e800d08be11c403490470e4a1dc400b400d804a412c044800d1fa600040a18025209616e444f81e4811311f48274025828600040068fd301b2022401281e2811300347e981b11ea2050c0a38ee100bf14c408f402581b2169402f904709560094268800d1fa63eec06880e31df2013c26c904501121fe2071cdcb0002050c0068fd301b207740f640d980be411c0068fd30002050c0f281b11ea206bc7d380750366410c0cc90fd03ce3e94255802509a2372c7dd80d1028e3b848bc92f1220240e433782b120a24654336919113cd017e01284d10286372c02f80d91dc2012c06f849d26e61af42e894e281bf11d4827405f80be3b8406cc14706d1017e2858143023d00960a18025208a017c7a881471c723b8202fc05f001a3f4c0d881431b96103a052c8910569026628e8fba80bf050c0129045207239ec268866f20a2413c12b90471f7611ec02f8f51028e3b8408e85ed0905017e23d800d1fa6050c00081b103ca010c77085310f0d010e07a852c804b119c73d841909a2010c692800d1fa600940a18dcb00be09e497f87390ff621042d283ed0c39017e0a1800d1fa64b348218025019601cc000805f0fee1fd43f782f70556201c05081a9034a41342008f511f4e26ec824405f908216947cd40439cf640e402f87db207239ec02f841909a23494021405f8e661fc440d866f04fa414481a864308024122021d0390086464439387c7082a4f9402f8ee101321fac8238dcb0cde41440d183fd09f2146c21285db05690266017866f20a2068c3f5904680bf051c7a887eb0a3a411a012c4af095a41444c0904c801b0714303851d038a052c770860701ea03340a19047001a3e9c08f85010a16411449483ff0236012c73d81850a4d00360e2800d02963b8430380f5028600040db9495069a01f4092809909120eda006c1c50a4241340d0814b1dc2181c07a80cd0286003473d807300be0ce4185852d208a1e6428e9047156e029401293071f4d009682681a1019a061401240a585564654044d1912575017e0068e7b038a148482681a102963b8430380f5019a050c4249281292a147405d8fa7208e2adc0c2846b004b0824821803700e6000495d87e123221cc48ca8085056209e417b9038801b07140a58ee10096181c07a81430235000605280a900021a4402f8fd3004a39ec006814302962124770804b0ec100360128e7b01b640e4006904d00be3f4c0d080e3209616ac06c84ad0002039c06180a901be40d40448279052a4f9430b879f0e461ca4821876f06fa075c7d382df1c61037e0d085ab095a1fcc6c9876f0e4e075c17486168113009473d80db20720034826805f1fa60684071904b0b5612b400086950d221a5c06180ab1b96081c13b889b06f63e9c8218075079e4572012c00d209a017c7e980e3209616ac25680e7018613643fb873127320224770805f1fa60364054818500490226071904b001a413402f8fd30b5612b407380c3007e063c9f5808680bf00348268001015a02a4055893101be39ec81c81791dc2017c3ae808904f209f416b90351f4e069c10382770312) (ReplayFast.packedGroup 6 0x14ec06f8a1f028b14d409540e7a9f604aa06fc0df0aee273206fca1903ae285c06f82a31441037e50c81d7142e1b0c06f81d91422039c0a28a0e83b31b0c06f81d7142e1c1c1c891f121a627fa0ebc5710a62285208ec94709e24dbc08e935c81bf287c8968835101627ec0eb80df1439075e2e8859921e62b1a073ca1f1422039c868912d0ca220cc4ad90cf1e5e28720e9c06101190746a4c9268838b14c450c41b7886a103456341b3a39250141ca92db1e3906be468831c834b014499241a3a92e17c20cdc5ed1f0e2eca0c7c58d186e0a6481b8f04831309549ea9060828b0e640a2942e82f31b04a5041718d3a3f820a8d4eb16762c9410b8b58825f38945c88bff04223182021c1510085025e3a48096824b1b6c345838281c704340858c0681731c0434e8661076602e435b80e2823b012c7e340e7872a0e741cc8a0d10ae283a071d02510de21aa06fce8f13c9036635288050c01028603f80810c9902661ce91aa812b12ac56d404985ea088c0438049013a0264a0880a10129031691c812a81430b941718b3e81330274024808704460bd405080d90286031480d89d720460d6c18f82f91cc219ec2e390d501321cfa06cc08700920274050822305ea0d8c80d80c585d250345cb40a1a81a2c8a04ec0490d9a027417280a117ea14c4a80857126be2262050c5a50d9a0274172804900be18f44a084d50aea540429b83630e9242ac0e78ac11fe102760438e610d9a0bd404e837517e9027629c853d0c7a0d8c83c40998bee12bc068930d2a42407c391861322d61d4480340979412286c10889f28093215404382f50d9620f43e980970d9a0f5c024863520f20d8c1ad815d02ae050c18f809c8093215404386cb107a1f4c04b86cd07ae0bd42fb809906c641e431e847b08ea11f422f906f20e241d402487d707fe101c2558e830fc23d043b8814b0292109c7778f5b0a02349a04cc85505ea026483c809f8a8218f204cc14310aa021c365883d0fa6025c36683d705ea0d6c18f80990c7a05740ab809d9dee3d9441780cd23061db473081910b5a112a04cc45f0d9620f43e983d707d6067c41d871d106a1e4473086730b5a12bc15f809926d60354871409981aa2404871409790aa088c17a8095a03656844e540879172088c0ba82f51396406c1b1855305ea088c45c817520360d8c4e5854d025501f6174848680f71c04749405f8a6604aa023d03f0b7a423c12f9032807f167c76240258a7204aa00bc54b002314ec095400d8002037c0234001802e41340089045008e00fc7e9800d0002009487b87292a42412c25f9226802f14540234011802e3b84023803f1fa600448248079001a0004827825720a212d402f904b01a2145428e904d1ea2009407481ab0e9e460c90c920109ee1cc415582b3208640d481c83e305e609e4148881b1cf5017e0008047093639ec25f80112092413c12b9051096a005c770805f1ea214a4292904d0ace13942d2807b1efa3e9a03dc0eb03120c8202fc047093639ec25f80112092413c12b9051096a017c04f904c80bf031400b8ee1007200340d5812506ba3e9c3a781892a49011e82380112092005c770800d008e412c7dd803901a20272023c03f1fa616e401f8fd3008e06c4000815503c9011e7a890470022412400b8ee1001a00e402f80471d2d017e00b8ee11ea203a40089049208e100c258800d08be3eec04f904d03d221843a740478fca1fa487b872d012a0d7201fc087008e412c2d580d50022412425981a100f2005c770800d00fa465439e929d22f6060c7d38099008e017c822904b01aa004482480870966068403c80171dc20034204803f27de3d4201fc001008e00fc73d805f208a013c049827900f603f47be9307006609b41b2837f03de47b481a407d80fa3d4404b851d0133011c8238fbb002241242019191008e11448254097808e00fc73d805f208a013c03d8087209616ac06a81a10af6004400b8ee1001a00043b681d303ae060c16f80931f4e40e4148829b01fa3df44bf919f0acd01f61558047010e412c2d580d503420034000807d2072025c8c1876d2415025e00b8ec71dc101f600b8ee101d2021c023904b0b5603540d0800d05be075c3b6918303d1017e0238087209616ac0089049001a017a023c07d008e411c4948096808f011c0089049010e12cc0d08079004a43dc06680a2812f011c04381a100224124066956f1755011e04b80171dc201f482280470022412400680991ea2147482389290139026600b8ee11d8e43dc39491830eda025c15580171dc201f48228047010e0684006800100d2019c494845f097e13942d280d903ad01f604381a1002e3b84006809900fa3d44763918321ee1db439480e30556025c0e883cd0142019a071c08700fa3d4400b8ee101d2004482484b3034201e4006873480fb038c7d395dd0a3a411c0718fa700fa004482480cd010e12cc0d080790e7a1fbc779407d81fa06dc03e8001055603042619051057e0ae42b1904281c7033400b8ee10132004482480870966068403c800d0abe38dc3e0916f0eb2028c3b482ab03a203661e680a185b64b9c81c4099802e3b840c7849b1cf5021e8268515010e3eec8268099013f00042609298810f021c826403f802e3b840c7803e810f145482380112092005c0438ee08133145482380112092))) (q (ReplayFast.packedGroup 6 0x470c18c8a2f0cfa01841c78a3f04ee280a089d117106e02669a2831880031a6c000870501be02645128203145e0c0c87f8a030226172c1bd8211233a1ea44ea87950ae64a4c7558a4e82271a6c000870521fe280c04c8a25040628bc06f83030526085c37984cb0632294c41287a90ba21e541bd81132525026606f837b0132280c5ef821122aa0b8c52987a90ba21e5438e82850227098c22b937681333f24000ca3f01be044c180800114ae0e741bd82e91cce280c1ce86ab0b5202641e88a530ca21f2c2e8895b0c921edc7a68a2e8003044c02e8e6914a60c7c000837a8227037c51f8a2503b2280c089817300ba172c734837b025228bca3e86cf291904a636b86b51fde0eec0949077036e15840c4417382261b5c51f81d91406289435a80df056e28bc1bd89d5074e0a4c0b98573149d044e51f81d91406289435a80df0226295c15b8a2f06160dec1d382930766294c32985ba8767172c34d862b2612068ca3a91f70aca293c7d4856f14a10e9e10882f505ca176c1118e73067d0ade15b8a5682271a6c08941d9944a0e9c4ea86fd00ba172c35a886d0af2076452643a786f6295c06f8a3f07660a4c5e983a7071e28ba1d9ca5710da0ecc1068b2902d628ba1d9d30917ca294c4728a2e874f3ea4528857713a90e0e1cf92a487031694095437d901608542f1410d8ea604340878a7486f7272429a837593920db44f989f70a660b5c1bd89f9225a20ec38e881306ea2c444fa437b8b0e1e2a1bac9f706ea27b42e890f30f150dd6280857102564d7c4f7436d86da14c41b689ed26be15c44f7436d825614d40958375041a27dc09580df0d9620d4899836c86ef0834084887286eb17d438b85330c750db6758843d0a66179a1b4c5cb1c5104b6380812c86b31a9c721434d87f21d5a19cc4ef10b502a638380a88643175449e42f98d7626da17bd5771ecd001e331800681ab263c06a42f39ca6341a16fc6970a450b6e3559018820b341c08240a981520dda16bcad916e614c45b8857914f90ade5018a3f0dc627aa15ac03b0aae1d7a06ac0d51e650a6e8e188dd041a17044da427da25a20ec38e865321a23e140f4918d0aee09f214acc8b05260a6c14982951576322431d912d0b9220d489982b5041a26d42f442b595760c740888c7f087a34ec74042ab8d4609da14dc9370536173c5ba429b99160a54644835f0d461b1c41a9133144a2aec0858f01063a047c1068ef1205d0a5655d8e9d0af2151c63f417b9d0a05ea136c2fd04d90a4e7528af30af214c4686427d835a12b41588a1284af090c7d4423d816a02e414a8c571f92316411e808d18aa302c05c891f219620d43db8257059605aa12bc0b5011a31542e581ed1cea095c2ca8c5a84af07b40468c55210a302a11ecc59016a02e4a99823d18ae1744a85825718b508f605a85f7047a09f462a412d8722200a05ac0b5052a315c47e90b6816b316c0968c0b01722ab405a829303d902d614a8c570ba230a42b980b5189504b614d82ab0ca230a40968b4685570a5462b85d1185202e44ad8649283607b41318c4b05561edc3e591c9168d0aae1b6816915590a6e05c839510ae2d0214ac5f700be0a5462a8145025610f469c41d98a9e076214ac295101e20ec0a2898318b10a5614a94390256106420d90b6852b02e4149c3ab216d02e605c814518b102e674480b884ef1b1c41a883b0f22095638e8137a182045498040b98172315c3528b9f18b6194c13b40b98172315404680b90d86315412a804881730a4c1968905186a2d1c0328a19026e14dc93b407b8cc21adc03d80b8852710f4095427d98ae09f462d85cb04af2ab42b98257189509f634e91011d2219443528b9f04ef390c5a3423d98ae1b0c11e8419155a15cc625841b025509b634f84ef10b62bc212acc590bb642dc12a8c572a16174462d8257a1e604aa12acc5518b22fd4816423d81da31620c9c23d042e0b941468193032a0c720c9d1330f96064c14e423d842e1e4c3ca91170f9e33fc18e421f8d3a440209bc5cb027607ec54c87ff026d082613a820a840f17344aa41ed825614cc09582090a6a07b41068a8c83db14d466b8207041240bc11e8c1b0a6a335c1038cd50d4a1b1441a913306320bfc104821d043e07b434e895d0da508f660d853519ae32f45b081ed040e33545e182e30d4a1b1441a91331786467417f883b0f0a09841168065146a08f422a8cb2847b28d435286c5106a44cc8ce82ff2965081e29a8cd70d9620d48998c1b041217244da820d03da1afc18c82ff19c6522a0f6c53519ae082463586a70d8a20d4899820719aa17240f689b4840f14d41038c1a844b17448794209828a335c60d84eb19a5081e66b808d19a6335c63585f71eba40ba0fec54f025507b61069003183507a6329919883cb38442318e0a83c70d8c61f41d788de023472d41b380c20d8c33540df8366075c50d869d01be1c042cc89a9087a27342b9841b142d06ce0e28a1f01be1b2c41e87d3142206cc4f241dd8aa204aa0ecd4fb11863d9a0e2c535002100061ac8775046e00020dbc6fd20ee0eec185852281bf076450f80df1436166421e81b701e607740f18a170ade07120f1c4f10ad24dbc8408fc683bb076450f80df143606dc2cc843d01e628842bd86e10ca226bc08e91f9094a14c486f41d98a6a16620ebc0df143e) (q (ReplayFast.packedGroup 6 0xefe1d388890402042476687b9222e0bdc4558fe510f90e9e0ec83490aee0e9c1df854713790efe151823d04020a8c11e810b0a9e21da1d3c3a7076f0a8c09543a783b215e44cf41d9829a07641d381d90aee0eac0ec888f076e0d243db87cb0732449c1dcc54310b907661a4814d03b2224c4b985790a8e25aa0ecc3ab0692076403a807726da1edc3e58399069214ec8e488de876f053403a8077111e4db444943a78aee224a1a4c8b10aee15e41a489b8869f1a4c45643498a622672198d0931fd60f3c839431580ee1e4499d43138422233206dc07101820c7c03a80770f7e3eb449880db06620cbc40f425192a23b34487424f9a5e241a0f3c21111a905360f3853b124e22c4128890300e601dc127838d12c23b343dd87951d8215e44df899d029a3dcc196424f849e43740f3424f8d3e093a128c1e72132093e4ce857911610816760906d0f2508069ad8ecc83cf051445885771371053603980771d8210f44df41418c1a51a208dd0c510b23d5c40c40ff8282046c07f9411156905060a0912d106a202c095814d09e2074c24241538832106a0a0c0ff224244b441d883d0e3a1f4c55293f90479046e2ed811b04f2049e361804882371b2c095808d1d22194408d883b0e3a176c33884d50a66017208dd4110479045e2ed804881ff50442bb823c81f3360c6be866f1b0d02ce2bb888881630edc11e405380a6054c248951280ff01fc04080b1016639c200dc69f009e049c28182430036080443480ff0cc23f2c71a803301f2142407f8fcb0036013c08b869f024e140c0a08243040221a42e886611c6a00cc1f58103262603e429b853103ce0d8417f84990552222c1068e9f01be3ddc4ef40ff8a6e049c121820110d2006c027869f0282140c08b85310d7214cc1b0811b217a538c102803301fe14242d786db28a21ba43238495087a164a102c69f0d72090c27783130a11080602781270d3e050408b85310d7214cc12184ef049e0944189853706c21b6c08d90bd04020c5208dc5cb040a046a100c1170a6214cc85e85af01fe514437482010c92164c1478438862707fc2ec8b3684a30b5400d81410d3e013c0938503022e14c435c86612a2e3f647e585d11c6a098c148803307d6040c07d853706c2079c74f888b036e274c3da89ce849f013c2998531022e1a7c0a0824f00361ae4277853729c61432127c5cb040a070629b811b86c2079c7f88413011a277200dc141024e045c2988533009e13bc34f801d00360c547e78fcb05fa14dc08d41418d3e4402093c243024e1c04401412784e20b2c08b85310d7214cc027824309de53ec2cd83bd0da241f44c58fb90a6e1bb429782711efa4d641c38313077e050208bc2430dfa53ea052d1fd0551013e0138695061a0c3c02780a5020a193403f80330a6e093a082c0810b390296027805300a2012c2988533094612942458aea809f13bc17e8027061e0c34121804f1e46049a027c0270d2a0284277850d004e0c341878433044d009e12184ef12ce3f2c2ec85cb0bae029429880270a66013c08294ad0f1a09c442b8fb9069200cc0e08f52820b013c29a8533004e029429889671f961b0412184ef0d3e143436d80550b36041454a8eae809f14d429b80271f961b0412184ef0d3e3c8c02781e307c1013e29a85330a6e009c052853112ce3f2c2f385350a6614c42e5804f0771009e29b8535014a259c2eb85cb0bb23f2c360824309de1a7c2998117004e006c09e8e8504a218e4551834f07ba0f7c1d34117814a259c2e585d909de045c113834980aa143208bc0a50d82090c277869f1e460bf41f040a592ce175c2e585d91f961b0412184ef0d3e045c1a485330a6e14c429a811b1e260f6c0528251068d046e2e5811b00a2012c1dccc8703ce18e420a4349848613bc34f886910520ee208bc1171f9614d434f84ef12ce078c09e85cb0bb21b041218349069e4c8c128434987b20d220e0c243038209c41d584c6838307049a791ef190910561b193d52b1627a21dcc869049e1e041dc811a83c704f4187802d0d82078cac9441394923eaa0b8c1711c71103e2bb8a8482e338ec187802d004e00bc27d801b0a82188434e817115450ea634e89e30bd50c8621d842d12f21a7422c862d0b920c841d4403f9f321ae44cb803f0cd21682206cd7f0db5102623092fe87fb07e471f43f98af230c21f8c445009e0aa21f6d42d183d038eaa380e3157a043c55043eb81fe3d521f3ce85272d0f56a199376878b24d471143b7a20a07b21d9c2e915c90e9e81f8b8d06f50ade9758b308407470c0f641838f92060c88241b7825206dc0ecc53b03d9062659b8032825304a451b85cb031228f451d81d903da15bc2ae8a3283b3080c518935f03b1080e0948a371476062451e853109de07b48968833219e4d842b78a32825328ec09480de83b315c45194189831228cc15181ed036f15dc4e841898ae627420b9c875025504b6747892326ed000600080de80fb05ac0968bd88003000452a807d052604a6a87837a80fb172c03e820d136a2934095857126be293a03ec37b0d3a000452a8fe9144a044c3e681290db601f452b86a311d228bc0308a3f04ee0ba41e88bd5140501f638086ff147e01f4528412980022954089879302521eac41e8983225a294c52b951704c6090c9498a028253000452a8fe9144a) (ReplayFast.packedGroup 6 0x1dc9b7800911f2520446c40098f2201cc03b85730516220a001c28902f6000c21f832d002a12443c8807300ee002200ac43f0f2201cc03b84a300964dbc004c0091d8223e42b98882801326942b988aa800701c48998289062a1a7c0018031005e13cc24785d7085e105c28d82c0800701c48998289029a0c540bd8791101601cc03b80fd0cfe024c13a800910e6005420c805700060c5c2f0837080af01c40498275002a21cc27a807500f202b424c8eb3062e3e8a004c071062a024c13a80330602002404d807500f2042407b80f5063a036c8bc90bf01f63e5c0b08fb70292015a07dc69f0c8a26d407d86c10461036e0388275006603dc414814d079a039c361807500e6396472e8645214a0d82049c3010cfe01c410580db01261efc07b8345006626d40c3823081b701c403a807900ee3ecc32680f70689024e038848b09320cb41188187006603dc0499143071602ac06d4231853e039a105c3010cfe039c0388873041608c424c8015030e0a7e0468948846301e403b9017062e3bb2105c07300ee39bc18b8002830f039c038802d062217641058187045a22b432880d881fb05ec0a680e7051244cc1e686c3063604244398048815b01c413a803309320a7c139869f06f20dfc07e94fb04620edc57880ad0d1a395a056c0ad0d32191c373866c853f053403a80791f7a3be41bf829f06610ede0a683cd01ce1b0c0468361115615242bb89b0862b1a5c17f831b02123cac17e896882f70534144883d0fa644cc03882710da2244c1c783ab062609c4106831905fe4d647f9817a86272f94106831d02120bda144c7b700e20a241db831312ae0eac18a807d13310c561db8289107a1f4c48a80e70c320c521dbc2890ae20a0c2bc88a0862b039c0a682011f5e0232141c3ab05061edc0a6807500ee24249b683b712550a1e18a8286874f4dac0a6428985120c56039831502990dc699d890086a7013c0954349841a3dba0a6c0e7029a1b2a189cecd12290a0e3db8ecd050508164908ecd12bd08063db8251040a3b3410042058f6e255c7668250840315c44ac414d906a1edc0a680e7040a02341008313043e1c041c889211d9a200c4af4313906a0804073808d0f6e0c4c4a489c106a60d244af435380ea01dc1b84349915615e44cc909913620eac2b789a48627080441990cf00e20c4c3288349120e24ac1c1807d12110d262e58201106a0d24038807c86931edc7669133125a223c8018579041a26d44ab4313840220d43db8349045e0c4a1a7c2f712ad0d2603a8077120e24ac6a8837112110c4e41a87b71d9a0c4c2bb8d51111d0c4e6a881ec850715e4447420181ce0234100890111da172c14189b5051323d4143c57911050a0e41a9133041a400c47542018402039c04688350f6e1e4403980771d9a0a2414582e3041a0a0c143849111c2231c817869d0b9617c452c92b3071a15ac304800700f610142ff835324d90a1e4d289590b9626d41c68b1302550a0e2b8856f0ae60a1c2e58282850f257c4cc89b1071a1c1ca7d4283936a2272100c0e7011a20d44908907117a172c3c880e706b20804328820d0c8e26d42488251922a15c448c420581ce20d43c8814d00e601dc102825128220a0c45e4251829a20d410287b704a2018414388890aee15e411e909912290a1e0738ecd2a1e231a128c0e703a623bc76688ea840b20d4102879100e601dc12888bd050e0a0c4754287850e087c49542879066433c0738071045e08f42b7853f1231094641a82050f6e3b3412880610f6e3b343c888c7050e23bc1088200850f0a1c32988ad0d7e1edc7668071111e15e44ab9099092607b42b78958850f1edc76688c701ce4a8c477888f0af2013c4ab425190761c7403089651d2219444639377043e23ba102c7b712423b34030895e840301cc03b8286829b243c0a688f300e601dc0ec88350f220c4c145414d829a039c0ec8833219e08044be820510ae0e548688f2f069d08160ec88350f6e0942100c1d9106a1edc0a6878d04a1076636580e6829b243c49980e700e601dc0ec88f3029a25d42e586af0f260a2c10689b512d615e444941d99266039c03881d912ea1abc3dc83c904a1076604680e6829b01cc03b820481cf039c0a6820112d60d240ec854712e507662bb81d885070b8c14442018af20762073c0e7040223ac0ec80e704020a0c2bb88fe850708040ec80e700ea01cc14188650392042c0cb87670fa2501445b42838aaa0d22100c1d901ce0d24039807705ca4cec3ca87cf0aee0f5c0e483a707720a0c10043b981ce0d241088200874f237c2aa886285070b94039807726761e543e783d70f26445c0c8831c840302e42aa80de83b3039c1a4807300ee220c0ec889d1112080443e821105061e4c88b831d021e21742aa812a8403053444980e711060b8443e41d98692151c1a4814d1126229c073888300e601dc2a5889726761e5c41691fe81cf076407383a7040215cc4d04201874e15cc1a4870301ce0ee44c880e706921a6c99f89591232044410043b98a8e0d221d3c34901ce22842b885351139076607385770ade2282073c3b90aee0d240ec86fd05460e9c07381ec83b30ee40ec83490aee26f438183a703b225941a4869b267d0ee61d381d9069222d444782a30dfa039e1c780e6874f0d241d3888904020efc44e810f0771))))) (q (q (q (ReplayFast.packedGroup 6 0x25120ffc6c3128a172c61b8e290a8a18ea04cc20d0226209c4d786510ce2134498080f704f21aec04c81ff087a30da0ffc2a3150e04aa04cc5cb204a28b4aa7869d041a1b0c2f7863b08be02641518d3b0255026689f86bb0dba02642528573009a08844bc81ff14f61c041d8920f05bd08ee106827904c647dc8fc81fb00aa08ec7488061059908ee13c828504760ada07bcbd1022619443c980f6802b005426a86cb10761c7433886511d2244c417293530aee29ea00ac5cb0b4a09e400a89b5025500562d286bb0dba15bc0958a870029000e00193a284a3000c13e424f8006393a118c00307d1082e0019174840b000cb0f4201800653c20fbc0030e29079e001922a83b3000c83d41d5800616c20e7c0032785072e00191808387000c3a240a38006028a0ddc0030e7906ce00191948363000c3a1419580061dda0c3c003108505ee001914681ef03dc4d7416199ce2be4085831b220a0bfc8108cc2829b2e645e488e91779045e027855881f7123c25e40db81b6072c0e48cf481b7290c0e68a60816703ec69840ad8126005405980db015a017c577857900363422056c0ad0646045c0a68b21041a0c8c2a286c7106a44cc8e19550829b32ec18186c7238e20d40849133063208344398506822f1bfc080c69d267d036e049801500ba14e406d40fdaa1e251207dc5791611039ea7d8afe81b7006c09540b3838a346c56785452171005604980ad038a005405980991a36036c0738ceb0c5a26bc2c293d500e206cc18583bb241d039e5f98cfb05ca194431f91330f224b1c18e828d032a2c3206dc1c500910266049801501b602b405981c50132039c16b821117a2044c7f486510f263204142826305f1039e024809901ce3fa407d86c70e7e09dc41a865116ce31d43c882f901ef098c83540db812600540598365015a2f745e780db17de02645978f8117e21a944c1871b106a20f489987d316425014106819f1fd20c9418e82bb029600e406683a5231601a206dc015038a045a059c1c5015a02cc0248b21041a036c5f98ccf19f6470c3d4879504a9036e10680f71782470c3d5883d179e026406d86c681ef083407b8cb104ee03ee191805e81ef08349c191c30f521c743ca8285051a098c04181d509a24d42059cbdd19c202cc65d40db890e0992059c0ad038a346c02e82e515de03dc2bc8341041a34247b78000802b024c05681c50166346c02e80db19762bbc2bc8d09002a03de1818aef06321eac2bb883d04ca1b1a06dc05d0d3a1c044d440b38126036c05940f58af234d206dc0db01ea03ec07b80fd04222e042bb8a8081fb3fa407740fb8a8a063a07bcbb1152e3adc088853317c503d60308e910ca2036c07a8b5f17a22f0207ac05f06461b1c41a91332386039e1068b2081b72fcc5c280db1d2219440308a4b199d036e038807b0b0902ce04980b317e62e146a982e3101a098c265878328fe036ca8b8b9481b720341318e65199e0c0c4c2950b0b0902ce0598899281902ce5c18bef04222f447f486511d223262056cc33013714e485b4099a7064c7c5e740938136024c2998d1c81272e1c0e28d5b01263554a878c52812707146ad86cb106a44cc0498099041a400c6294099812607146ad86cb106a44cc6298b0f0af2077c69b8f6f14c9024e0e28d5b0132024c8174099970e02645c381c51ab61b2c41a913318a608348e18cd10126356464f806119fa0ba45c381c51ab61b2c41d878504c208b464f88352266470c668830b0d4a52ca049c093170e02660328a648127327c2fb8099012602b204cccfd18a62e1c17481c51ab61b2c41e87d310761e1441a9133280a47240cf8099041a02b67b7809b9a6e15e4587409984c2470c0fb82bb074a1dec1224093841a07146ad86cb106a44cc62991c300c2334203cc4d5039e495a03bd3970d3e1e0203ac1b1131901ce1bc8373038501c664e8b8517be2fca02bcced19e61d2c677404b898206ea017c9df14d215e42988a5e804f3e9448e400982021272001c003106a0762001c02f0006039c004820d0096015c038878d225a0c2c013899e80e30024106802f00ae05341e683bd0919015e3db814d00ea015c038824f121101c602b80030f6e039c76690cb1259015e004820d009600bc00187b701ce44b402b8ecd12ca006c4ab4057809e2452004c00301ce002402b802f2266039c038807300ee241c189940d129101de00190cb01cd01ce48a9003127501c601780032266039c3c6912d0d8e43244954057805e140414180570ae214040179133040209443c69003127d002600486c680af015c2808283005d015e2b8800300ae039a025c5710a0200bc00180e70506012c02bd12d1355012e280802f077a0a0c100402f8f2205340398077005e012c14388f503ce2452025c0030f6e1e4407383a711d63b344c188ef0d8e22b435385d1214a23b2017d33b000644cc073809911d500263db913300ea01dc33e836f06322422001c003051205341e68531016602d2001c7b70f22053403980771d9a000c004933b11dd002600182890f6e012c106802f00120812017c2890006012c3db8ecd005d012e3db8ecd01ce1404899831d0632042433f867d069e435c102402f842a231a00ac20d0013172c4da400382f60a240018009087a088a004c28922660534001820d063a04240bd879100e6) (ReplayFast.packedGroup 6 0x17c31d85ef034627c471e83a8805b002403d954f0d721a7405386c30e0200b41c683ad235e1bdc1798edb070e190c01f8d231a7e47e42f6863b09c2127a016c009005a01ec81740478d4e1a947658c92805b029c0c78009005a1a7435c9304805b002403d954f0b961b0c01680471c5213d4026863b08fa52ba023c0092a9e3b9c095402d8012172c35c869d264e1a62014c6cb03d620d200cc6f9099e1bda004c009003255cc02f4019811a029c00480190a8a2bfa00fcbf50341002638080090722200c053801f1d22023438080090722039a00fc01f00120e44a07805d0e0200a41f78dfb24ea1bc43d88f8f198e20c44c440298012007c1c88869005216d426180e11ef20e8c4cb402980120e44434801f0d8600a44a683f70b66045a014c1dd005213349b99289093900a600f940f00ba1b0c7c7815f06bd009e82c83f0803f199c0048029003e1c041c880270f62262407280c080531c04488401f8e0200241c8801f004f0b1c6ce401f89861c0405380090722007c05481e8803f00240ee8391014e1c046b184e510d20fec06e801f072a0aa4046820d0ada05a43639135036100260ee8009011a15b436388352266009c0538e7d00523d7c0469003124a14c4595402995362abc8aa8a84804f002400cc0a703b100260ee940f014e1aec4a68e910ca255cc00c80290012007c36c82230a1e011c4a2401f929a0ec438083f7004e0fea004d57318ca0774a0786c3005a007c03184112512002424f406380ba3e3c1a888790ab100b602e940f18ca077422e86c31f1e0d4400c95731d2225341d887012a8a071c2878559065610fc4bc901c805355cc00c83b10d8600a400e802d00621ecc4ed8558805355cc0ee86c300c200a4031868b18ca007c22e8e910de23c4c2c940639d220ec43809469203900a674895730de2006435d81dd281e029c38081b9059a403c1b38fb9152a05c40e34019aae63a440ee940f0052006411480630de21ec20eec66124720772054c3b1078602a44d680c083d3023407341dd814e542c0ecc08d1a0105a66068c4d155e307418481690e41075663681df15a906c68e18fe918d9029e2cb870120ae1ae437c83b5014d0686101823c82ef07fc59f4173852a3012096cfbf1c8d03b67ce8ee509760e7418087d30f561c7c1e883d32006443c06981a103a9015e8aa937923d10046062801119da08e434e805719de1724a318f3512da1acc7ba895280233094008881d19e1031607680c519da2f3402b8cef04722d9417a938b0426088c19f901b0c5e0d540ee8cde81db03146768bcd19e2504461240c5979a015c67785c9002233c4365883510761e4438e8b6526ee19446128d7120d5015e02b865319e619440624057825a33c402b82570255015e5e68057195e2d949bb82551049015e11c812d19e203b4679805719da17dc1858173179a172c5b2823326ee208c8678f2f072a05dc612821108920f520b9c05719da25b403e412d81da33cc11c831f0d96434441d83950e3a04b41b2830b02e626545e641739f0a06b40f4918d05620b9c2568099074104b60768caf19e6015c6768c2511d208342fb902e81db004467886a5002233c4076867f0d9620d48998c2500ae33b42fb8ff9205d03b606c873f050608e43658835226630945b2825923861e34657405784720c7c2e18c25025a33c436586a5205a4994a08883b0e3a015c06c86730ce2035c3af82af220d015e02b8cf3184a08e40968cf128222f3407684190d9620cc41a86a50b8619443c68caf247205ca096c05719e6309411c812d0ca23b641dd8caf060626145b2412d80ae33cc11c8b65025a08843c68bcc80af176c2fb86dd03b206c402b8b6483b31aa432993bb102e2d920d8c6530362076433841b18ca606c433981d9904a202c6128ff516c906c625681ad04721aa4329831f0562035c0d887c522960e8413e87a9047617f450388151016309410b8ff503b108ee11c831f0ebe08ea13ec6a90ca6170c407881326ea1d7c30041cf8ca6170c18f86cb01b23e140f4902d21a220ec3af88130e3a46b477e918d0956035c0e74239802e0044678401798e63094180801704fa33bc361823884fb0044678827f04f90a0e9c58bcc84ff09fc679801119e231cc35386c71066433c4b68283184a3fa41068be50a7e32bc8028adf12e233a2141cc25179a00446788c730d4e1b1c41a91331e6109fe0088cf118e61a9c36388350f6e44cc612830104fe0e54a8b8263255a32bc1658bcd233a2d9213fd0a3025507760328a40802f077400b8cf083bb0774590820d18e63fa461241dd83ba33c413ec08d19d90956899947d184908ee8e18c2484732d944c28ced0bee33c431d8983106a44cc18c820d1cd508866128357195d07fe6168c0283d744ccaa9858d053251f461b413b84fe2b4c54041138642241204cc7c5036100865de8cc100ba0a4c66191211829005634e820d0226209c3c986c304f2172c07b81370042026400a91f70476068c31d807b0cc22da493a823903d5008610680f70226209c11089af0ca219cc33882d905ce13444d786510b960834089884b063e04ec61b8bd703fe10f47148eeb0dc217dc7c0860b0c1a06b425682d7032a008209dc5cb0275088613c820d01ee08848fb91f900aa251c2988c36844304ac11091f721022512110d2b30922)) (q (ReplayFast.packedGroup 6 0x1a6c34e9591240a022c04386870d0a1a2c8a28233266a47bca5040cb8292368a045c1150d3e00b4365883b0e3a20d43db868729323ed408e800b1aea05342d293d51bb20b543398679095e058404580cb17462d2c109816881971a7c01681150d0e52647da93d5051e42545a5408b819612bc15e84cb0af2022c399872f0e7246b43f687fb0cbe13643518f21042a43c20b0d3d51bb2098c34f802d1a9231148908be905220a3c1388d751b86332406581f1042a4cc495694f72299053634f812a823b045434f869d1a8215e458c4115822a1a1c34f802d29323ed408e86431c424f546ec85fb1c224dcc238869f005a190c71082bd0d3a05340b2816082d3057c6e14165846e194c34e8b9082c3194c654414d9c36117c18f800b1aea032c0af814d1b85057e34e8ae6829b07c412d92e925e90476352868705aa1bec32341158d0e1a7c0169499022a3884415866d099a13242538e111c2e100c74c8e112a8a3a5a08acf710d0e1a9434f802d29323ed416a880b022a0a44929943909a21064252411590161a7c016869d0ca604bc9ba40f78d0e0282078c1d70819023e70d808f0001039634d869d04461a7c1af8db7001a05d40a8809704b602345be88851691035634e8c5d181a2d24630875b1839023eaa2928b08ce382a036c07f00f90176a1d87bd109d000600081450a760002010cfe906ee3ada000c0e500da0a4c000808f0b6d0006072806d06d61b2c41d871d0526017400081d305ae18f4a878c3d039e30e435f85d100422e649bb8651202100868f890990d12313c467400181e20394036836b00ba0a4c010800115f22a9c56e8acd039e3e2ca1790c315e9000602e8573000230f45dd8165186500063658573107a000471580ad0f7a3382000c293281a083436588350af220f43e9913300ba00040e780d50022089467240019a2605842a4800081ab1b2c0e790e9197e089465c402181e2039403686cb107a1f4c149805d004203542bc80f717322f843de8bca81ef504408a80df0a9230c2078c06d052603940788ccb075655ec06a941107f103c6072829300ba01fc2a480f101aa15cc07b805389e2099c43c805302390456a0884ff184503de4338c3281e3017403f869f06d60c2c365883510160a4c1389359071e421c8818e7907560e2443c82fd0a1a2bc420c87411f6903565499411154d023ea8782d680db039403686cb10761c7441a8791011e035410682d701cf4ddc08a929281ab172c4da8c310af22a9a047c2d7042203da036c0e500da172caa7869d01ce023c10689b50be619d45ed897b1195023e07280e70b9601b406a80f117c21a8c16b86cb107a1f4c41a91330632053417f806117960c948e4822d011d03c607286cb106a44cc0168b171369039e03680d501ca01ee2e58f350d9620d4899954f0d3a090c69480e7041a087403d40e78b963cd4aa7815e81ab039403685cb2a9e2e640b48f3502f230f406a8c230722039c69480f102bf0cb433a818881e334a42e58f352a9e1a7410e8bb31ca2116c078848f033503c622d8e070ba61944a30833a81cf01b407285cb1e6a553c817863b043a0ea42f740d5879a0394365883d0fa62eec078406d8b960394073815f02e61a9c03680d502ef26d4106827681ab039c03680e502be05cc2d2802d05ca1a9c363873f24a620f425787d3053a47d4a05839b01a901b607280e702be05cc353818f005a1b1c41a8833107a1edc867817700da2f840d0cead01d901b607280e702be05cc0c7802d00da1a9c363883d0fa60f345f283f501e3472416b406d879a083416b90cb1fd220f403680f0831f14c40af41738bb605cc298802c82bf039c072815f1906063c5d682e5090d063e07285db02be05cc0bcc01b0059057e07280e7079a0b5c8658835107620f4899871d0fa650140af9155218e16b405a415f81ce0b5c17480e5219620f43e9940b1eae172c0af89b5041a3fa45cc81691829057e072802d1d91039e16b80e50bb6057c2e590cb01ce05e46118fe91d6e08344da908d002105e641990cf106a1edc89980e50b9600240bb8fe9041a03cc4da817920162f6a0bcc0e50b9626d400488350f6e0e445f28ec90796098ca7b8ec282ef2e6461e8169182a05c6832838282d3553c03e415f82e6002463840e78b960d648658651106a26bc9ab87912266098c8aa9293041a26d424888ce81cb2bdc2bc82691a2102a6064828105d9029e35691c922464472047c39502f1018e361835b001a018c0bb407b86320bfc728402d805a04aa023c58d0532504457f402d801201ec361802d282a0e4c7748048805b0024361808d005a429c29e85390c66047c1b08e2c805b1bfc9a6800900f60e4c047802d008d023ea8b83732145011e03d86ff0546002435c83230d8e20d48998047011e23ec818408f98ea21346134047854601ec37f80090d72005c47d8be2805b40bc023800900f60a8c1068571005a005a03dc07b07861bfc7ef92db0b1e090c1e088b31dd214e42c884dd011e16fc2528b15126a102c013407b80f602341518afe80f70a8c7828009210640bc10682a31fd20a62031c0171fd22ae463d81110d4a3f52016c6c7106a20ec3c8871d005a3fa4782402d826e2e6a004c009043e00b201fc63b040d00b60168e910cd2002403d86c31a7e4f344a683b12a9e172c35c869d1dce) (q (ReplayFast.packedGroup 6 0xc6f68e05079e0ac434586d91c961e6c0548ddf04f235d41648ed301ba012c1c24075833e000c6f682b104be033c70881e500d6079c39584b909621e847108e171c96190c6ef40698d3a1a6c86d806908f218ca034c005000637b46e18e051c22033c12f803b00a216d422f806b09361c943758d7480a300ec0018ded04be0ac46d7819f00a212c424a8e1680a3000c6f680cf0016082a002c0510009010e3438a9d0c8d00662a9812a800b0064238801908be010c36c86d500d2382c01e80770e1a00146cc815700ea000c34e86d903f20ccc8cd8085990a088a03ac0031bda033c708869d0d0e1a1434d869f0c4e376412e8ecf1c4201d46ef928d063e075a03ac4c30d361a7c3278075005a36bc0a5802e80ef1a7c0ae811e800b000c6f680cf028e5174391874d000a0c7c09840059c2201dc0028e771bb100160a380031bda033ca2e87231592387c3a680e904ba00149818e21255e381203bc6870d0a414c3aa862680d311f400cc0012a720794021953900061a7436c84bf1bda033c111815b04f211742fb85150a3a387c6cc81ab0032187c6ec825d00d212cc70b84970c860a92034c2af032a05ec18f83cd08d100660d580031bda033c34386850db21b547108625056612ec00c80a30e1a43dc0a3835c80a30154001869d0db2088c98a849b0149010e34e869b1e5a37ea020c03d007636ea012cd750936079200cc0512365002e36c86d51b5e052c0a4870d00863662001c085001617dc34e86850d161a6c34f8025063e00640348139027a01041a383ef012a147428c863d08be11ec23e8077019a000c301803b1ba2375c6e78dd51e0e12dc9868acb029635a49dc8d7a80ef36846d48da51b5a36ac6d382bb035a12dc0688e4d0fd2070a001c0950d3a0214012868b00321a1402083470d361a1c00580690a3a3e5431e847d08f6117c163851907de04f409f81390bee0b5436a8689010e22448e7815b04461e3c03b809f04f2129c9838fc3017e000c6bd814b017902fe7018dff1c0208646b74003819a0aec00181b30e46464439b845302963602043cdb31b8236f46dc8dbb1b7e12dc15d80871c99027e34e88911312088a04ac0190d0a01a400586870a3a189a043c7e904010106034801900161a1c342851d0c4e02141f18025075e01a409f80190016147428c808700824d9a043c08507ba01a428c8df90a3a37d41f18da3019a002c2fb845f08f611f46f98df70b560252034c019004a021400586850d160d2c1ee951880330094042800b0bee1a2c043860d0c26006403480bf013e0f740638da91b6236246d282bf035254e422f847b08fa369c6d580d1049d031e0a1869f0296052408f8d78813f032c6c74069810e1a7434d863d004a0cf404283330016021c3098df50c1a37f46f8831f079a17dc22f95cb0fca1f0c1f285191bf10066012822d05aa1a6c03481390666037c1bd80bd042a0062034c087045a0b5434e869b00d2027c05ec02f06f647ac36540698d16021401280bf00d202f205fc3ef07c64d8a05ec00b010e184c3068025063e02142fb869d0d36368c6d48db11b120f746d281a90c7a117c0de40698016021c309860d010a1a7434d80cd00d2363c6ca8d9b07ba12e46c8819f057e18f422f8e7e80d3033401d8087004a0c7c34e869b033a04cc87b87291e1601a2043c025045a0c7c04283cd05aa1a7434d869f1bf60f741f78351066638146d78d99033e052401780df06f604cc365918310761db43c28261042a20042bc8a5c804b021c012869d044648f4042869b0a7a15046b180010c7a37ecaa28dc307de145478b8bf4810f1a6c1af80bc804b021c34f8024817b1a7436c86d50d361a7c08f80f0810f021c04282f10d3a1a6c000863d1bf60fbc1af80bd0a7a139470d80bf0a2a3afc78b8dc3171608f410a8d5c817f551400040bd80161a1475d40878d3a1a6c043863d1bf60d7c34f808b8a7a04aa043c08d0d3615041af8018810b021c04586d90d0e1a7ca4c8c4724d21bbc09585390109022e902869b06b61a7434f82231b6e05d43668151005a505c097839d1be1021e342868b0d36021c16282c32941021e8ec831f00161a7434d804925ce0bec93482790186021c04580012a7236bc70d95451bf6187c1b1832f066638840a18e051b3212bc15f81ca811717dc34d869f08be11642a083631ada368c6fb8df50956086490684531be6363c3f0813d0e62516c77a9598810f1a6c34e804904f21a1c042891708b215041b18d6d1bee37d410c847b1be5021634d869d009209e4000863d1bf6386c6ba83631d7e050c84a903a80831a7434f802b0d0e1a1409a862880171a7434d86350015006634e86d90daa1a7c72d811f0819002e0438dfb07de36bc1ee8e05033e1a6c04585850d0e1b5405f827905de006405e950921c23ed4710800b02be35d46e18041018e195415f87188033021c04580bf05de09e46fd83ef1b5e0f74702819f01ee1a1c342868b0daa262425380191f6a265424493d50016057c6ec8d751b860aec02080c702fa06ec6cf8731030a021205fc69d0d360782043c0f70d0a1b5434d80bf240a56446fd831f06c6050c09c8d99010e0f146d7819d026643dc3948115058e04d4934808f1aea117c3ec4115863e1a1436a8e210dee1bd4388832f118216846ec8e1b01860af425781ca810f) (ReplayFast.packedGroup 6 0x5172018c5f700061a6c22c8de70956101c98687e70286452c1af831f1c8d00ae01591f9000a07ec79c93148057000c0098ded0006004c6da800b1b9207c401d80052a8237ac34d8025001e17dc34e863d08be4bd4391916b047e54bc3058f071bcd004e007869b0016009401885f7000a000c34e86d92a8200ac6ea866f1bb2376c31e80130c16117c1548dd125ea1c8c3ef9231080e374c24c8dce8057003c34d800b004a00c401d85f7000a1a74a96877922d61cc4391916d08be010431e8e1b005608ac92c8e0a806317dc00580051b6636fc46d866f1b7a370c3058dc4804b009412f825d1b6500960018db504b63722009c00f0bee1a7434d863d08be004c0058005000600946da8dc92a82180c97a81750d4e1c8c39f916b21e100962fb866f004a36cc6e288db0c1636f2012c69d0d361a7c0ba802d025e434437082b1095a06b401d82048027002c00280031baa37ac6df954104ba1624a96400f80160014001869d0d361a7c31a8ded1c363764aa082af04ba19bc710808f08be003c0098dc3056a4bd418f872b2b221e841e682ed04f204ac2a980e480271a7411191f904f235d4aa587c6801f1a6c34e86351c36000c6f6825d0cde388415795410db21b5434f8ddf004a07d4009820d0446003c2c28b8f26ea20443d58031063e4a34af2803902860f9c38640318d362d340018ded2b220f348e18788801f1a6c34e86351bbe0094343868b0d3e00b400786cb05a6265441988191fc61eb4816831f1fd20352009c025000637b434e86d90d36370c150821b02ea0ad418f808c80170014001869d0db21a6c116800b0c6a4f546f68e1b004a00c46e182a104be05d459a8b330cde004a018c0030d3a1b640fc8084804b1a7413c8223000637b46e1827b1bbd002e01b804100160094002803100790106002869d0d36117c31e954480631a7411185f70062183470d8e111b86097ca4340318d361a7402483cd044617dc018866f1b8a097c01d8f071c2500c670e8e0f1b7e0acc12f803b00621c8c39587df0f424e840548e15093235ca01ec69b0d3a00dc0058223004a17dc00280410c1a18f401e845f0096383a020d54508fe000201ec0410bee1a7434386850d36188c31e845f0cde384c7068dc5080e496c0184037804a0014309861f1c3619bc710400b804a00140058e0f1c2218343378e12801700942fb800500061b6401e860d1c365514000847f00160aa46e18499007600c401b8e16807b09e401285f7000a1a7434386850d36188c31e845f0086012c0288e0d007a101c3f087e90e621cb497f80311aee0ff46e240518cde0092025c0032a821a6c70e8e09056612e4986824f028637dc1af832f0666380c0d48d968087000c36c800b055212640218dbf1c2a00ec7688030808719bc6e28e19007600c401bd25b246100962fb800500061b646f68deb0c2618340688de71bde119401b80431ad6012c150919b1bc201641998de31b1a0afc0d4824f108e00946f2404b800600142fb8ded0c26379c3068def1bd6010c6b580371b6a422c34e86870d361a7c0ba802d025e37840258de50932191a025c0d100061a6c203930d2322050c1af832f0666196c6f18d8d035206ca021c0031bda37ac2328001010611ec252403780061a7434d800b23660ff41118de5006a35ac13c8408804b12646f4400b80aa46ca002c00500060094005845f08e211dc23e80411c1637b46e18e1100621c8c3ef8e4d257617dc25b84b91c3e4abc710403184be266a015cdc3000637b40ac8d7480170004012800500061a7436c86d50d361a7c01b863d1bda370c6d7825f019e00ec00581e5006200ac02181b500ce05243868dfb029e3662021c5f7097e000c6f687230e4a45ac398952d02b237646ba82cf0c3e037424b8e210182385c1598199265500c625f8daf000637b428a845d26e6147470f80311c2e36647139491096605241188dd88017000c6f6825f0936002c0448d74806f1a6c34f85b9008605542ac4025804a17dc00186870d0a00dc028845f08e211dc23e86271c22414c7058ded05a20ffc12f80cf25ea1c8c39587df0f42113c9d084b71c2e387c040891d009636ba028c0372a7237ec0018ded1c0a0ac434e86d90daa1a6c02883fb1b5e02741b183cf04f2050c79240518d361a7c2dc90ec808703842da85b909ca12fc14b4037800a1a7434d8f2d1b85009603480252a76381470f84df000637b40028dc304be0ac42dc8daf006e4dcc28e8e171b3212cc0c340379b5e00146e1803b1c22014403a40258daa1a1403486f9000a000c36c80250552125c02140258daa1a1403486f9000a1a7436c869b004a00dc092864f00ee117c31a80031bda370c7028e1f1c42033c12f803b056206b425d81e680ef01a400280030d3a1a6c2728633018603746f68dc31c0a387c6ba8e2100760ac40d682811e3100de01286d50d0a01a437c869d0d0e1a6c32e900f092a00dc00086331386079201bc6870daa1a1403486f9004a197424b80050006117ca9d8ded1b8635d412f8106804b01a400280030d3a1a6c25384bf09b6000431980251bda370c7028e1f006e032414082b1035a1c62034c005000601a4020953b1c1637b46e180cf04be01dc2da845f00d61c9439881591aea125c70b847107e6384203bd53b000a370c7028069008236bc28a80748097)))) (q (q (ReplayFast.packedGroup 6 0x9940168093225e44b4a688fd505fe20d441e820d0fa601442bc84cb002233148108be280a3050c02582490056169413280411faa083422f805080ab15e469840518af203cc698404b8082117c01585a515562c3413286c9106a1ff4021803115f63f548e3820d0d02141420c841f01e62c22021c5310055010629d802a806b5454439402b804a42a485b80410aee00d401580410aee2b44239802b008215dc56883030126010c586802d10e23ddc084820d10e603f45844043808215dc02080ad15020ba42a1807913b1010611e80411a96071407e8d4e808308f4012802b03da33d45838043012602b422f80410096298402883930256172ca7d8e290dfa18ea028c54302f2353a025c02519ea08f4583804b03d901060128cf5005607b4583823d00822984025cd3d170101060128cf5047a2c1c01581ed0086010464b80930096353c29b802c80971bf41aa86b080870e6487488d30d9629840fe8d4e80830e5c02080930f7a01744278d4d1f3a1724328864905b6098c0c881808083010c6a78b8105d2029c95481bf1a9900ae0e2802b01de012c020802b00a20094007805519ea00e411e4055a19620f43e9802500aa25bc6134055804a003c2bc8039004208e2028c04b004a010467d8c511a9e0734174896f00ae3d0c3e58bf31a6a44cc01183131aa5012e02085771701010e010802c808300ac0128aab15c22afc0e28b0d001e2a0401cc6a7265e1f341748021281600b40494035828a2c32015c02b028a42e2015c02b005a013c01586dd06ca02b4365883d0fa620ec38e831f004a42a437290c726020a748fa84af09ae0afc0cf8099074900ae01286c30e1200ac01a8041007242a437281931a01010601286c30e12000c99f403580062aac5849411267e2a5a015c6c300560094384810080571854365883d0fa620ec38e802500562b849fc8b06805704ac2bb86cb107a1f4c67a829d0a6e036a012c025038a00ac00486cb012620d441986a3226600d4020804300962fb48908d4b025610f4273829b00c207b2025c003080a14c402081c5005200aa021c03502fe08f2020c025009e00f6095803b800647c2011c215004500e65ce80ff189900deaa78d290b9613bc38789da806b00940308025038a00ac00480930b4a42d43658833219e20ec38e85770256522c2d388a309de3e24585810904d900c6085810f15f500ae56785312171009601280010a6600c2012c02b038a00940189099217100ae00181c5004a00ac6a98bf318a2085c64e803501261aac1808b0d21721c1c4d48ccf073e41fc2658447236e1ebc210841d031a062c0b383270c62134c7b14035804a07140158d53193a314401a8bf30e020c049e0900d0b0a1e8c35b91a30cc21bdc1ca83ad199e0cd4a8b40358e0200c41c894fa806300940e28ace805707140128c51193a00ac5f98b8500e2455431882e30b0a1ea404185c90f2a1c748358263159e52bc26884570ced00ae0e28025045e42e2012c0030036002404986a3004a04ac782932f080a1ee442581712aa5009600d8531004a008485b4025957e15dc64b401b811a32646268b0901663adc085853714c5004e299858c801f0c7c046800b15ca1a9c00780111a1e30aa007c6a70d8e20d48998c2b03be14dc523400b863e1b0c00785f7001600b429885330c660702005c6a7134e002c18f808d18c2004c58e86a722661edc801820d091a20e466e81832679004e18f808d00162c743538bff05ca1b1c929873f106a134432887910ae6024c248864b0942098c041933a801f002c18f808d0d4e1b1c41a9133001e004c58c8d6503be00b429b8a6c80270c7c7f4820d0d4e023436388350f6e44cc3618013005a545c13190c50036075429b81b680370ef40244013863e3adc353808d0d8e20d4899800b163a27840ef853714dd003e353831f011a1b1c41e87d30016003c6308c5d07a20f5c1ca90a31191003e18f800b011a31840168b4905c2006c5d0400b873a0c7c04686a70d8e4344422883d0fa60f4400583b31509002e2bd8651073a47242b98e871705001635190d11f1223a438d865b008a09ec91b400380160014001869d0d36003c2fb802b004a004c6ee8dc92a8251148b587230062117c31e8dec8063000c34e869f25ea01ac0378db5006a00e40a18e85024235f2009c69b004a00ac00785f700160014001869d0db2004c1118e8504f2321400e81ef2a8200dc6ea82af2a5646b48b5879d0e460bb41e6803108be18f470d40378006550436c869d044632140f7801d04f23a142fb86d50d3e00ec01b83cd007a01ac0378039028604846bd870d01f2236c3058d80807b1c8c395916b0f4254ac17682ad1b8d00de01d80010d36000c36c869d044632140f7801d054a3a142fb80310e4645aca95800d2b3a00da01dc69d0d36117c31e8ebe80631a7c035806f0072050c0909598804b00ac007800b000a009401880030db21a741118c85003a0a9474285f70d361a7caa0825d1baa37640068dc70c7a00dc0a183e706c635ec0a581471b42362c23d847507be14646e78dd11b9a375c2558407035a345a01bc45f1bb217dc01b8dcf2a421c8c3ef840708b2374201bc69f115e12646e88dd32462048c3f480371af500c601580030d3a002c00780050d3637ac6ee8dc91bc255046f6863d006211ec6f240378e5a) (q (ReplayFast.packedGroup 6 0x1c7436182590b1619ca052c041011a02540308ed30012389404f86cb1066433c41d871d239628ac76f865120d2005c3388673283a07cc2c182ad01ae12b432040958bb6010404682230d9620d440586c30bbe40ac2e0863500c20254500800c812b02342ed86c3044640ac31a86cb106a202c2ef85c70b8217949ba809f10761c7418f822d025a025480987790fde029432886430ce2100481340a58d86508a04ac6cb106a202c9ba883b0e3a1e1418f8241048a0b7404a8672808b011418f800d1fc64cc4956816301d60e540fb945f0b8a4d7446e84ed002d027e04f86510d9620d42658791101602942ef85c10c92506c1318017252615cc53a40a58bb6010404686510d9620d42658009042638940e78b4b08da027604e8016813f1b2c41d871d26ee03fc3658835099629d42bc8531168502762b987468137083c00d409981322ba2025c2a3009502662988b1b0af2350a04ac2b3057a0982049c10d2b2d000e0018fcc811f000c123408980062bc2043c0031365021600194708107000c7eb408180060f6203cc0031ca101de001878080e3000c202406f80065292034c00328c5019e001937080cb000c4b14059800613a202ac0030db500e60018698806314f40148055006200e402c820d0af23fa44e7405980ca000201cc03900a900c602a8001006201ac000805500520834032806e80ab01ac0148055041a44347f480e280ab000402c806b00ce01a40168b3b169e2d0c3658833219e20ec38e80710ca2296402a4071870619c459e84d5071a2c4c05c40698d9620cc867802d117e2cec5a78069070601f459e4069805a2d3c59d86510ca635445a589771679019e035802d0052083402c806704f21b2c0348835106620f41b687b7219e1eb43e9807116762d3c59f86a71f3a3ab408d865100eb354459e40718d9620d4038810f199a3f52038cfe916a901be7f48a2680d3000402c802900ce553c361806b005a083436588352266019406f91c302d604a2033c06b005a00a4106806f0022019c0348fd51fd2043c511406f80d600b4365883b0e3a20d489987910052083402c813700de2fac5058ba71f622ee2037c06b0d9620d43c8883b0e3a00a41068059026e20f43e9806f175e2e4c886810f13f901be7f4839d23922c8a035c537005201643618003087a4b442e5863b00d6110c82a82f680d710f4298806a80530164014954f0b9639ac2f989b5005a0cb4218896900e205ac365806f0b1901c60018b771dbe506c13a84fd134501be00185cb136a00b42f9954f0256101403786b314722ddc76f8c4f04ea13f2037c83d0fa620ec38e85cb136a00b498091f50ca22964782839d155100a602c85cb136a04ac9af80590b9626d401480590d8634fc02c85cb136a1b2c196954f1cd617cc218802d00de005c2b88833219e20f42fb801702563c142b98299155208bc0768ade80df000c5bb8edf283609bc304803309fa2db4081935c80d706942f340698af22a92033c6a30d4e31f202cc08d005f00bc02c800f158614c42bb8ca080b300bc0078b04808715c4621402f8086017402c808d001201a441a91331cb600bc88f8ae280b314c4046805d00b2005c0048069106a44cc2b78a6680b30234021853100b23adc77d405980ba13c4084887b0a62002404680691066433c41d871d106a44cc42f80431e560bf40338e3312d2299c02c88950aee169c58c4069a25a568a033c043011a0174004913300b2019c419912c80cf1b0c0338a2902de0162033c1d50251017629b808a80b332a458e81db14dd015e2b7801680ab15c400b404b8ae6005a021c08d155e010c2bc8c42808702345a4853700730004018c06501bd00be621911f192100ae1a6861a804b2024095401ba25a20f43e98833219e20d43db94b11f161d8c89b91e7285e069c15c80d309761902002c399000a3e2a00bc0170a7a00aa00bc031002e071401740178096005c00d86cb008600b4049803921d2009441e87d315fe50340239553041a3eba01cc043004a2c247c1804a804b00e402a8a9700862bec45186cb107a1f4c0168093004a01f409d955280ab00ac00d804b008616941328277042230da01cc01b0d96012c021802d012643a42bc8993198a01f45f18307186d006e02180251489005e0258043004a006c570801720b631d200dc01b0096010c7828039186d012e02182988083176c0934031805601040008545009600c4033804100ae00ac2d282650002015402c8b0880ab019c02b8041015a00042bc80551f020944699404b80ba00ac2d2805704ca2aac0e4804a80cf0104000809b008200042998057008202b48908067152e1b2c41e87d3106a44cc02e802b0b4a099457d8031016e0c7418d86592aa5019e02b8041015a00042bc810b1eb214cc5bc405d808202b402b8025184e2b84085805d19ee3d645b3405d804a2b84613810b0082015c01585a504ca000402cd09b1641015e0208001005615445868041000214cc07a40518e160e3c1de8271066e123484392688083010c020404b9a062d12020c2990286012c124802b0b4a00940288419008209940168093225e44b40ed94d11faa19fc1828835107a202c3b291330fa615e40088c8d198a07241eb83d31e8e0e542ee816d032e058c14e919717c501060208ace80a3010456781430096092401585a5004a) (ReplayFast.packedGroup 6 0xc0088007005e14e4002401d80224a8c5f34005800600440038004802b00446308c2b15a63072003c007061e0c2c34b8a8f000600542988007061a0c2c36588352266000c2e88353003e3fec2488056803300445ff919d18c1001e003801d00321744012401d8ba2028405580bb04d61a8200cc0070486174435f803b01422024016806900061b0c00e94a1049601e421b80910c7a008426e8b15094a345400c85d100de4a52010c6c3027e4d8c02e8362803b174403280690076007412180a100ce20241e39205004209bc03c84370122009c02c84a48043090c2e886bf0072006464282a507fa00d200ec27122062efa003c5d1101204ac0228003804200a43658835226617443618023005600742208f350be6013410684a509a2000c17f935f002e000418c93530ae22e6a001c003000e1afcaa785d1007200cc29e808f006e01040a0877d00625462020c0592a9e26bc039886a806f1744332824d1f2900ce27186bf0ba204fc29284dd0d4232b4139886a80571b0c01080290006553c0898d290ba200ac01b832d0cea278c0448035006500de0018d292a9e17442f68037061a25e40828d18806f553c0018d2900561afc2e88039010600d629e80850efa1a3c018c08106c5000e35f954f0ba239ac96881a30752278c1258002805718341258682805300840958023867200da010c02100d604ac01880218b923cec78181f91235006e299806a802b004457f400580be00ba000c02b0042172c0118001005a42940354001800a008c00080150036008459c913b16de0184014820d1dc5005600a8533009e01aa00dc0050b4a04ac00d8035002e00ac35186c30a6610f4079936f187629d201ac56f000900ae008801b1509008600280210022103a010c021000a00543658835226618448e1820d0069008e2998014804329d400dc577000900561c08004801714ac00b4005800a006c36588352266002c00a823d150602c40f6810b23860d241bd40158a62002e00286cb106a44cc0058015125e1b2c41a9133000a0054882857916b9005602a8a74801704ac29e8092800b0014185801b0d8600840058533087a55dc079804f0d8214dc9b48f4503c613bc89f80768017006c0058a7510fe00b4002816b00560054539400b803600b401080052a9e05ac015820d0046002a015c5cb2a9e40bc59086750be6082404340238036001436588352266083400a831d02222cb2010c0610009006e002801116922e24542801b004201845b140218d9620d4899801129aa14c45be401b80222a145c48b490d9620f45b5801b16c61ef40258b908037004454286c3009215cc1d5801680172cfc5a782ab1645001600280090042006c0058b3b169e2cf478a89771695002e0058009215a00ac2998022805700a410683191fd21eac8e88b5a804700247c085531956024c8e3400b80221b0c0054021800a0044361801b0042002e017800b169100861c68b128037004411e80471711002e5ac85450aa62df44428374800b002c011800514ea2a0c53b86af0036212c0168a8903424742002c04100161b0c1ad8051003600b40028b4f16b600848504005802200ac59d8071000a2d42038c01111c601f2015c279073a3dfc0388b4b0056003440c90d10ca2446403a407186021abc89787cd0651014600580b5008f2d5c010812a80830104005804716ae29dc2bc801b16a9011e3538047164629d449785cb02ed011e010802d008e3bfc3898b7e808f0c040238b3914e60444897404785ca1c4c696404180162cfc5a98a7b004215e40624023967e2d4c0118f5d0051008e7ae8b2080371514035400b80222d64008800b16d5006615081d1054d0046023808d0d9620d402085db002208343d284191d0a006c00c8041071e0c2c3c681d304e2421c7f98bbe8033176c020804700221b2c41a820d0f4a106400c801b813a251c048822680330234008820d008e1b2c41a9133238601040279552802301fc020807100a201c4023802d003200043658835008209e4008841f0af20df43d28a8914f6026c53c4011808e1b2c41a80110036008c5ae401b805a011c36588352266010413c91c31fca083c00d8b7e80ff0104027808c80e3010401d8353011901568828a78803314cc00c80550a6604ac26f86cb106a44cc023831b0cfe4414095880b0bba106424e807f012a01c424886b2812b01043658835101644cc023831b0cfe177420c849d05fe50c41069105107a1f4c810807f8922554a02ac533008e543c049404780821b0c03f8095008e005c12185870e12015204ac08d00824d7c04a409d84de0d0a03fc08d008200ec11e800900fe1b2c41d871d164e073c4e38057015e11b47b58000812b013c14c40478ade02d2022c53126be011a020c6cb106a202c02085e50832177c2e0883b0e3a011400b941b1d46444a022c041013e50342b98a8a8083176c020808d0012027c71281cf00c223140228ed31dbe0272022c09f008202340048e25039e23142ed804506a21d243618095014a18f429989390ae2239c00b40a58d9620ec38e90bb0ca2097c339409580c253e4365883522662c8c882810b0e8d01162ed8041011a027c36588350f6e44cc4198009012a389435181cf00c253e446280a5001a029c59180452209029e04f8041011a002471281cf118a17442ed86cb1076))) (q (ReplayFast.packedGroup 4 0x1b0caa780091a522eccaa7842b007d00360bc80048013001400180010022006c0168009001a31746068c6107563e7c60e400d803600b400280030b96016a004c01b005a001400180010d86005c004954f04a642dc117902f00fa0d6c365820d001a20f403183ed0fa647241cc894a8013004401785330085001e80191c3035d00163618003000e0024024802d0b960012003c00300020044009800700322e849c38c5c8033001c00186c30b962ddc0028298800f004c00380010d9620d489980110032007c1088747003a00bc5da8533124a2caa00ec011000600041088bfb0ca601845e28f8929aa042c00e8537012d007e0008003002223a47f4801f270e2ed40308bc4803f329c0308cda8033004c00383cd0002000c365883b0e3a204c41a91330f221b0c2e5902f16ee0014106801711d2039c7f48319063a19fc502814300322edc0308bc680333dfc7c286531dfa06b42c080d9046a0e843e180a305d63c3433b4013800e1b2c41a91330026000400186cb10761c7441a91330f220064817820d01ce2a7c5d38f6d17d500660088c6113c204bc18e40138006000400886c30a6601ac31d806106d20064630830319b900162998004800f000400186cb106a1e44361804910761c74817820d01ce172c548858d0026001631d8e288007) (q (ReplayFast.packedGroup 3 0x2ecc03e820d00021b2c41a91331a52001a001c0030d8618ec0048001000a39ac1b4820d005a01b43658835226601ec0034009800200140018011001215b40178533005a002c006800f18f232a40098f89106a20f48e38c6d22661f4c36f4013800600444c18ca6801b00140088009005e14cc01e400b8022002401785330d8615040eb4009800a013c00180110d86002408f8e5b0c6a3c0401e836280131504002804f01161b0c0018639000a004408f8e5b1e020d8c01d811680030044006801318c2000c62e80090d9620f43e98833219e00140008f691efe15ec1ca8857002a00ec11e857d0015004e0028003205e) (ReplayFast.packedGroup 2 0x714001800126be0012001c5310003000400187a7025500060958003000213c442f83ab26ba099c240811900a50006000812b0006001c0058009042a054c223400180020262005c001130d00260009090800f00046b3400580022b3a001d0b9000300240018b21000a553c299802d01f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37843 : (runProg 6 (evenMask 217) (s37843,get4 s37843 0) p37843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h52 h56 h64 h78 h84 h90 h102 h107 h108 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37843 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3754,Z7474,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4771,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),(R Z5313 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),Z6574,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4054 u78 78),Z7707,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z4913 u78 78) u84 84),Z1088,Z1088⟩,⟨Z1871,Z5446,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z6980 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z5016 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨(R u126 Z3294 126),(R (R Z7135 u28 28) u52 52),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z651,Z4482,Z651,Z651⟩,⟨Z1490,(R Z5165 u84 84),Z1490,Z1490⟩,⟨Z2415,Z6142,Z2415,Z2415⟩,⟨Z3506,Z7273,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3825,Z7517,(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4798 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1728,(R Z5339 u90 90),Z1728,Z1728⟩,⟨Z2659,(R Z6710 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),(R Z4091 u78 78),(R Z7751 u28 28),(R u7 Z316 7)⟩,⟨(R Z1124 u118 118),(R (R Z4937 u78 78) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5488,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z3018,Z7045,Z3018,Z3018⟩⟩,⟨⟨(R Z490 u90 90),(R Z4291 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1352,(R Z5056 u78 78),Z1352,Z1352⟩,⟨(R u107 Z2226 107),Z5688,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3341,Z7173,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4623,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R Z5202 u90 90),Z1574,Z1574⟩,⟨(R u107 Z2446 107),Z6298,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3550,Z7313,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7587,(R u1 Z41 1)⟩,⟨(R Z941 u3 3),Z4828,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u102 Z1757 102),(R Z5375 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u117 Z2758 117),Z6900,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4130 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z4959 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2012 71),Z5530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7071,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z540,Z4340,Z540,Z540⟩,⟨Z1386,(R (R Z5076 u84 84) u90 90),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5774,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3386,Z7197,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z751 71),Z4691,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1597,Z5227,Z1597,Z1597⟩,⟨Z2507,Z6390,Z2507,Z2507⟩,⟨Z3609,Z7365,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z3978 u84 84),(R Z7625 u52 52),(R u4 Z159 4)⟩,⟨(R (R Z992 u28 28) u52 52),Z4876,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1819,(R Z5407 u90 90),Z1819,Z1819⟩,⟨(R u117 Z2862 117),Z6925,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4167 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1193,(R Z4983 u78 78),Z1193,Z1193⟩,⟨(R u102 Z2069 102),Z5590,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7097 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z593 u68 68),Z4415,(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R Z1445 u84 84),(R Z5108 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2334,Z5845,Z2334,Z2334⟩,⟨Z3447,Z7243,Z3447,Z3447⟩⟩,⟨⟨Z804,(R Z4750 u78 78),Z804,Z804⟩,⟨Z1639,Z5257,Z1639,Z1639⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6494 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3644,Z7439,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3775,(R Z7491 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),Z4778,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5319 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2644,Z6610,Z2644,Z2644⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4059 u78 78) u90 90),(R Z7716 u52 52),(R Z270 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4920 u78 78) u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1899 102),Z5452,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2952 121),(R Z6992 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z440,(R Z4259 u90 90),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5030 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),Z5664,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3315 u120 120),Z7147,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z657,Z4494,Z657,Z657⟩,⟨(R Z1498 u125 125),(R Z5172 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2427 u43 43),Z6174,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3519,Z7284,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7526 u28 28),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),Z4807,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1738 u38 38),(R Z5345 u90 90),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2665,Z6887,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R Z4096 u78 78),(R Z7760 u28 28),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R Z4942 u78 78) u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1981 7),Z5498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z7051 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z496,(R Z4308 u90 90),Z496,Z496⟩,⟨(R Z1364 u28 28),(R Z5060 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2233 107),Z5697,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3355,Z7180,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4644,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1581,Z5208,Z1581,Z1581⟩,⟨(R u46 Z2458 46),Z6322,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3568,Z7325,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R Z7591 u28 28),(R u1 Z45 1)⟩,⟨Z956,Z4836,Z956,Z956⟩,⟨Z1768,(R Z5381 u90 90),Z1768,Z1768⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6907 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4136 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z4965 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z5546,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7075,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),Z4347,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1390,(R (R Z5082 u84 84) u90 90),Z1390,Z1390⟩,⟨(R u108 Z2281 108),Z5782,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3413,Z7208,Z3413,Z3413⟩⟩,⟨⟨Z770,(R (R Z4733 u78 78) u84 84),Z770,Z770⟩,⟨Z1604,Z5234,Z1604,Z1604⟩,⟨(R u121 Z2535 121),Z6406,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,Z7378,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z3988 u90 90),(R (R Z7650 u28 28) u52 52),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1049 u53 53),Z4887,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5423,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u117 Z2866 117),Z6937,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4184 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 Z1200 56),(R Z4989 u78 78),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u57 Z2089 57),Z5609,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3245,(R Z7105 u52 52),Z3245,Z3245⟩⟩,⟨⟨Z609,Z4422,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5120 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6050,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,(R Z7250 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z808 u78 78),(R Z4755 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1643,Z5272,Z1643,Z1643⟩,⟨Z2590,Z6510,Z2590,Z2590⟩,⟨Z3651,(R Z7446 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3783,(R Z7499 u52 52),(R u1 Z16 1)⟩,⟨Z875,(R Z4786 u90 90),Z875,Z875⟩,⟨(R u65 Z1698 65),(R Z5326 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z6646 u52 52),Z2648,Z2648⟩⟩,⟨⟨(R u102 Z292 102),(R Z4068 u78 78),(R Z7734 u28 28),(R u102 Z292 102)⟩,⟨Z1105,(R Z4924 u78 78),Z1105,Z1105⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5467,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z2957 121),Z7011,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,(R Z4266 u90 90),Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z5036 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5670,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3321,Z7155,Z3321,Z3321⟩⟩,⟨⟨(R u46 Z665 46),Z4559,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1541 126),(R Z5182 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2435,Z6198,Z2435,Z2435⟩,⟨Z3528,(R Z7297 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R Z7559 u52 52),(R u65 Z33 65)⟩,⟨Z919,Z4816,Z919,Z919⟩,⟨(R u102 Z1744 102),(R Z5353 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2706,(R Z6891 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z325 71),(R Z4115 u78 78),Z7777,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R Z4947 u78 78) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1990 7),Z5513,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7061,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z517 u3 3) u43 43),Z4318,(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨Z1373,(R Z5066 u84 84),Z1373,Z1373⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5762,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4651,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1586,Z5214,Z1586,Z1586⟩,⟨(R u108 Z2486 108),Z6346,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3575,Z7336,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,(R Z7596 u28 28),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4842,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1789 u3 3) u43 43),(R Z5395 u90 90),(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨Z2825,Z6912,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4144 u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u71 Z1174 71),(R Z4971 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2030,Z5565,Z2030,Z2030⟩,⟨(R u108 Z3117 108),(R Z7080 u52 52),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u108 Z576 108),Z4371,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1426,(R Z5088 u84 84),Z1426,Z1426⟩,⟨(R u108 Z2285 108),Z5822,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3425,(R Z7217 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z779,(R Z4737 u78 78),Z779,Z779⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5240,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,Z7406,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z4012,(R Z7690 u28 28),Z194⟩,⟨(R u117 Z1058 117),Z4896,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u108 Z1849 108),Z5431,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6949 u28 28),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z401 1),Z4200,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1222,(R Z4995 u78 78),Z1222,Z1222⟩,⟨(R u121 Z2115 121),Z5615,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3255,Z7121,Z3255,Z3255⟩⟩,⟨⟨Z625,Z4442,Z625,Z625⟩,⟨(R Z1473 u61 61),(R Z5128 u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6074,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3489,Z7258,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z814 1),(R Z4761 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z5287,Z1650,Z1650⟩,⟨(R Z2608 u118 118),(R Z6534 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3665,(R (R Z7451 u28 28) u52 52),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R Z7510 u52 52),(R u65 Z20 65)⟩,⟨Z885,(R Z4792 u90 90),Z885,Z885⟩,⟨Z1712,(R Z5332 u90 90),Z1712,Z1712⟩,⟨Z2655,Z6670,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z4076 u78 78),(R Z7741 u28 28),(R u7 Z306 7)⟩,⟨Z1113,(R Z4930 u78 78),Z1113,Z1113⟩,⟨(R u102 Z1957 102),Z5482,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7039,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z481,(R Z4283 u90 90),Z481,Z481⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5042 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5682,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3328,(R Z7161 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z705,Z4567,Z705,Z705⟩,⟨Z1557,(R Z5196 u90 90),Z1557,Z1557⟩,⟨(R u107 Z2440 107),(R Z6226 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3545,Z7307,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3861,(R Z7578 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z932,Z4821,Z932,Z932⟩,⟨Z1752,(R Z5358 u90 90),Z1752,Z1752⟩,⟨(R Z2716 u84 84),Z6895,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4124 u84 84),(R Z7801 u52 52),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R Z4953 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5522,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7066 u52 52),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4330,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1379,(R Z5072 u84 84),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5768,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3380,(R Z7192 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z745 71),Z4667,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z5221,Z1591,Z1591⟩,⟨(R u108 Z2498 108),Z6366,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3593,(R Z7353 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,Z7612,(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,Z4860,Z971,Z971⟩,⟨(R u107 Z1799 107),(R Z5401 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2833 56),Z6920,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4159 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1186 56),(R Z4977 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z2052 u38 38),Z5571,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3206 126),Z7090,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z584,Z4391,Z584,Z584⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5096 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2294 108),Z5831,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3441,Z7224,Z3441,Z3441⟩⟩,⟨⟨Z784,(R Z4743 u78 78),Z784,Z784⟩,⟨Z1633,Z5246,Z1633,Z1633⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6442 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,(R Z7421 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,(R (R Z7695 u28 28) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R (R Z4907 u78 78) u84 84),Z1076,Z1076⟩,⟨Z1856,Z5437,Z1856,Z1856⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6957 u52 52),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1232 u120 120),(R Z5001 u78 78),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5627,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3260 u125 125),(R Z7128 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z646 u78 78),Z4462,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1481,(R Z5149 u84 84),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6102,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3500,Z7267,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z840 65),(R Z4767 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1655,Z5297,Z1655,Z1655⟩,⟨Z2629,(R Z6558 u28 28),Z2629,Z2629⟩,⟨Z3691,Z7463,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7481 u52 52),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z4772,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5314 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,Z6582,Z2640,Z2640⟩⟩,⟨⟨Z247,(R Z4055 u78 78),Z7712,Z247⟩,⟨(R Z1097 u30 30),(R (R Z4914 u78 78) u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5447,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6982 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z430 65),Z4247,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z5019 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2141 46),Z5636,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3302 126),Z7138,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z653,Z4484,Z653,Z653⟩,⟨(R Z1495 u125 125),(R Z5166 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2417,Z6150,Z2417,Z2417⟩,⟨Z3509,Z7275,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7520 u52 52),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4800,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1734 u38 38),(R Z5340 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2660,Z6884,Z2660,Z2660⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4092 u78 78),(R (R Z7752 u28 28) u52 52),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1125 u118 118),(R (R Z4938 u78 78) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5492,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u57 Z3019 57),Z7046,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4292 u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1358,(R (R Z5057 u84 84) u90 90),Z1358,Z1358⟩,⟨(R u107 Z2228 107),Z5691,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3351,Z7174,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1578,(R Z5203 u90 90),Z1578,Z1578⟩,⟨Z2451,(R Z6310 u28 28),Z2451,Z2451⟩,⟨Z3563,Z7314,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R Z7588 u28 28),(R u1 Z42 1)⟩,⟨(R Z942 u3 3),Z4830,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1758,(R Z5376 u90 90),Z1758,Z1758⟩,⟨(R u117 Z2761 117),Z6902,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨(R u71 Z1161 71),(R Z4960 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2013 71),Z5531,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,(R Z7072 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z546,Z4342,Z546,Z546⟩,⟨Z1387,(R (R Z5078 u84 84) u90 90),Z1387,Z1387⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5777,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3388,Z7199,Z3388,Z3388⟩⟩,⟨⟨Z754,Z4702,Z754,Z754⟩,⟨Z1598,Z5228,Z1598,Z1598⟩,⟨(R u57 Z2509 57),(R Z6394 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,Z7367,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z3979 u84 84),Z7636,(R u4 Z160 4)⟩,⟨Z1023,Z4877,Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z5418,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2863 117),Z6926,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4168 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u56 Z1195 56),(R Z4984 u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u102 Z2071 102),Z5591,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7100,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5109 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2336,Z5852,Z2336,Z2336⟩,⟨Z3449,Z7245,Z3449,Z3449⟩⟩,⟨⟨(R Z805 u78 78),(R Z4751 u84 84),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1640,Z5269,Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z6498,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3645,(R Z7442 u52 52),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3776,Z7492,(R u1 Z13 1)⟩,⟨Z859,Z4783,Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5320 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z6622 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4060 u78 78) u90 90),Z7717,(R Z271 u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4921 u78 78) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5453,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u121 Z2953 121),(R Z6994 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z452,(R Z4260 u90 90),Z452,Z452⟩,⟨(R u121 Z1274 121),(R Z5031 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2177 108),Z5665,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3317,Z7149,Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),Z4506,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R Z1499 u125 125),(R Z5176 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2428 107),Z6182,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3521,(R Z7285 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R (R Z7529 u28 28) u52 52),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4812,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1739 102),(R Z5346 u90 90),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2694,Z6888,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R Z4099 u78 78),(R (R Z7761 u28 28) u52 52),(R u71 Z321 71)⟩,⟨Z1129,(R (R Z4944 u78 78) u90 90),Z1129,Z1129⟩,⟨(R u7 Z1984 7),Z5502,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3031 57),Z7056,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z499,(R Z4311 u90 90),Z499,Z499⟩,⟨Z1369,(R Z5061 u84 84),Z1369,Z1369⟩,⟨(R u107 Z2234 107),Z5700,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3357,Z7181,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4647,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1582,Z5209,Z1582,Z1582⟩,⟨Z2463,Z6330,Z2463,Z2463⟩,⟨Z3570,Z7332,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7592 u28 28),(R u65 Z66 65)⟩,⟨Z958,Z4837,Z958,Z958⟩,⟨Z1771,(R Z5390 u90 90),Z1771,Z1771⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6909,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4138 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),(R Z4966 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2021 71),Z5550,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7076,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4362,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,(R (R Z5083 u84 84) u90 90),Z1391,Z1391⟩,⟨(R u108 Z2282 108),Z5817,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3415,Z7210,Z3415,Z3415⟩⟩,⟨⟨Z771,(R Z4734 u78 78),Z771,Z771⟩,⟨Z1605,Z5235,Z1605,Z1605⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6410 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3615,Z7399,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z4002,Z7667,(R u4 (R Z164 u3 3) 4)⟩,⟨(R u117 Z1053 117),Z4888,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1845,Z5424,Z1845,Z1845⟩,⟨Z2869,Z6939,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z392 1),(R Z4191 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1201 56),(R Z4990 u78 78),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u57 Z2093 57),Z5610,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3246,Z7111,Z3246,Z3246⟩⟩,⟨⟨Z615,Z4431,Z615,Z615⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5121 u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6058,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,(R Z7252 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z809,(R Z4756 u84 84),Z809,Z809⟩,⟨Z1644,Z5276,Z1644,Z1644⟩,⟨Z2596,Z6514,Z2596,Z2596⟩,⟨Z3656,(R Z7447 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R Z7502 u28 28),(R u1 Z17 1)⟩,⟨Z877,(R Z4787 u90 90),Z877,Z877⟩,⟨(R u65 Z1700 65),(R Z5327 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6650,Z2649,Z2649⟩⟩,⟨⟨(R Z294 u78 78),(R Z4071 u78 78),(R Z7735 u28 28),(R Z294 u78 78)⟩,⟨Z1107,(R Z4925 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1914 117),Z5468,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2961 121),Z7017,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z461,(R Z4274 u90 90),Z461,Z461⟩,⟨(R u121 Z1280 121),(R Z5037 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z5671,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3322,(R Z7156 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u46 Z667 46),Z4560,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5193 u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2437,Z6202,Z2437,Z2437⟩,⟨Z3530,Z7298,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R Z7566 u52 52),(R u65 Z34 65)⟩,⟨Z922,Z4818,Z922,Z922⟩,⟨Z1746,(R Z5355 u90 90),Z1746,Z1746⟩,⟨(R Z2713 u120 120),Z6892,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4116 u78 78),(R Z7780 u52 52),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R (R Z4950 u78 78) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1992 7),Z5514,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7062,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4319,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5763,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3375,Z7188,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),Z4654,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1588,Z5215,Z1588,Z1588⟩,⟨(R u108 Z2487 108),Z6350,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3579,Z7337,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3903 u84 84),Z7598,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4844,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z5396 u90 90),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u56 Z2830 56),Z6914,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z4972 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u56 Z2036 56),Z5566,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3119,Z7082,Z3119,Z3119⟩⟩,⟨⟨Z578,Z4372,Z578,Z578⟩,⟨Z1427,(R Z5089 u84 84),Z1427,Z1427⟩,⟨(R u108 Z2286 108),Z5826,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3427,Z7219,Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4738 u78 78),Z780,Z780⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5241,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6426,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7413 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4018,(R Z7691 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4904 u78 78) u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1850,Z5433,Z1850,Z1850⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6950,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4203,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1229 u84 84),(R Z4996 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2117 121),Z5616,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3257,Z7122,Z3257,Z3257⟩⟩,⟨⟨Z638,Z4443,Z638,Z638⟩,⟨Z1475,(R Z5131 u84 84),Z1475,Z1475⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6082,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3491,Z7260,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z817 1),(R Z4762 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,Z5290,Z1651,Z1651⟩,⟨(R Z2611 u118 118),(R Z6538 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3670,(R Z7452 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R Z7512 u28 28),(R u65 Z21 65)⟩,⟨Z887,(R Z4793 u90 90),Z887,Z887⟩,⟨Z1714,(R Z5333 u90 90),Z1714,Z1714⟩,⟨Z2656,(R Z6682 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),(R Z4082 u78 78),(R Z7743 u28 28),(R u7 Z308 7)⟩,⟨Z1114,(R Z4931 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1963 102),Z5483,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7040,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4284 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5045 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5685,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3333,Z7164,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4582,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R Z5198 u90 90),Z1558,Z1558⟩,⟨Z2441,Z6230,Z2441,Z2441⟩,⟨Z3546,Z7308,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3862,Z7581,(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4824,Z935,Z935⟩,⟨Z1754,(R Z5361 u90 90),Z1754,Z1754⟩,⟨(R (R Z2717 u84 84) u120 120),Z6896,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4126 u84 84) u90 90),(R Z7810 u52 52),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z4954 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1997 7),Z5524,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),Z7068,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨Z1381,(R (R Z5073 u84 84) u90 90),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5769,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4670,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1592,Z5222,Z1592,Z1592⟩,⟨(R u108 Z2499 108),Z6370,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3594,(R Z7355 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3974 u78 78),Z7613,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z973 4),Z4861,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u107 Z1805 107),(R Z5402 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2834 56),Z6921,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4160 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1187,(R Z4978 u78 78),Z1187,Z1187⟩,⟨(R u102 Z2057 102),Z5572,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7092,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u108 Z585 108),Z4394,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5101 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3443,(R Z7238 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z791,(R Z4744 u78 78),Z791,Z791⟩,⟨Z1634,Z5248,Z1634,Z1634⟩,⟨Z2560,Z6446,Z2560,Z2560⟩,⟨Z3635,Z7427,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4050 u78 78) u84 84),(R Z7696 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z4908 u78 78) u84 84),Z1077,Z1077⟩,⟨(R u108 Z1858 108),Z5438,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u57 Z2939 57),(R Z6961 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5013 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5630,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3263 u125 125),(R Z7130 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z647 u78 78),Z4466,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1484,(R Z5150 u84 84),Z1484,Z1484⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z843 65),(R Z4768 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1656,Z5298,Z1656,Z1656⟩,⟨Z2632,(R (R Z6562 u28 28) u52 52),Z2632,Z2632⟩,⟨Z3696,Z7468,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3757,Z7489,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),Z4774,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),(R Z5315 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2642,(R Z6594 u52 52),Z2642,Z2642⟩⟩,⟨⟨Z268,(R Z4056 u78 78),Z7713,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4915 u78 78) u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5448,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2949 121),Z6985,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),(R Z5020 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5637,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3303 126),(R Z7143 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z654,Z4486,Z654,Z654⟩,⟨(R Z1496 u125 125),(R Z5170 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2423 u43 43),(R Z6162 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3512,(R Z7276 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7524 u28 28),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),Z4801,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1735 u38 38),(R Z5342 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,Z6885,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z318 71),(R Z4094 u78 78),(R Z7754 u28 28),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R (R Z4939 u78 78) u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z5493,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u57 Z3020 57),Z7048,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4306 u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1359,(R Z5058 u84 84),Z1359,Z1359⟩,⟨(R u107 Z2230 107),Z5692,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3352,Z7176,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4627,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1579,(R Z5206 u90 90),Z1579,Z1579⟩,⟨Z2454,Z6314,Z2454,Z2454⟩,⟨Z3564,Z7320,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R Z7589 u28 28),(R u1 Z43 1)⟩,⟨(R Z943 u3 3),Z4831,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1762,(R Z5377 u90 90),Z1762,Z1762⟩,⟨(R u117 Z2764 117),Z6904,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4132 u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1163 71),(R Z4961 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),Z5543,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7073,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,Z4343,Z547,Z547⟩,⟨Z1388,(R (R Z5080 u84 84) u90 90),Z1388,Z1388⟩,⟨(R u108 Z2279 108),Z5778,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3390,(R Z7200 u52 52),Z3390,Z3390⟩⟩,⟨⟨Z758,Z4730,Z758,Z758⟩,⟨Z1600,Z5229,Z1600,Z1600⟩,⟨(R u57 Z2515 57),Z6398,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,Z7370,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3983,(R Z7641 u52 52),(R u4 Z161 4)⟩,⟨Z1044,Z4882,Z1044,Z1044⟩,⟨(R u4 Z1825 4),Z5419,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2864 117),Z6934,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4172 u84 84),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u56 Z1197 56),(R Z4985 u78 78),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),Z5593,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7102,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z602,Z4419,Z602,Z602⟩,⟨Z1447,(R Z5117 u84 84),Z1447,Z1447⟩,⟨Z2339,Z5856,Z2339,Z2339⟩,⟨Z3452,(R Z7246 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4752 u84 84) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1641,Z5270,Z1641,Z1641⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6502,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z7444 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3778,Z7494,(R u1 Z14 1)⟩,⟨Z864,(R Z4784 u90 90),Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5321 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,Z6626,Z2646,Z2646⟩⟩,⟨⟨(R u102 Z286 102),(R Z4064 u78 78),(R Z7725 u52 52),(R u102 Z286 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4922 u78 78),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1902 102),Z5465,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2955 121),(R Z6996 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4262 u90 90),Z453,Z453⟩,⟨(R u121 Z1276 121),(R Z5034 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2187 u110 110),Z5666,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3318,Z7152,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z661 46),Z4510,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u126 Z1530 126),(R Z5177 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2430,Z6190,Z2430,Z2430⟩,⟨Z3522,(R Z7290 u52 52),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7547,(R u65 Z31 65)⟩,⟨Z917,Z4813,Z917,Z917⟩,⟨Z1741,(R Z5347 u90 90),Z1741,Z1741⟩,⟨Z2695,Z6889,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),(R Z4103 u78 78),Z7769,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R Z4945 u78 78) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1986 7),Z5509,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7058 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z514 u3 3),Z4315,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1370,(R Z5063 u84 84),Z1370,Z1370⟩,⟨(R u107 Z2235 107),Z5707,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3359,Z7182,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4648,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1583,Z5210,Z1583,Z1583⟩,⟨(R u46 Z2469 46),Z6338,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3572,(R Z7333 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7594 u28 28),(R u65 Z67 65)⟩,⟨Z961,Z4839,Z961,Z961⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z5391 u90 90),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6910,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4139 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1171 71),(R Z4967 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),Z5559,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3105 108),Z7077,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z573,Z4364,Z573,Z573⟩,⟨Z1392,(R (R Z5086 u84 84) u90 90),Z1392,Z1392⟩,⟨(R u108 Z2283 108),Z5818,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3422,Z7212,Z3422,Z3422⟩⟩,⟨⟨Z774,(R (R Z4735 u78 78) u90 90),Z774,Z774⟩,⟨Z1606,Z5237,Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6414,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z7401 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u3 3) 4),Z4004,Z7668,(R u4 (R Z165 u3 3) 4)⟩,⟨Z1054,Z4889,Z1054,Z1054⟩,⟨(R u108 Z1846 108),Z5425,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2876 u120 120),Z6941,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4195,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1203,(R Z4992 u78 78),Z1203,Z1203⟩,⟨(R u57 Z2100 57),Z5611,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3247,Z7112,Z3247,Z3247⟩⟩,⟨⟨Z620,Z4432,Z620,Z620⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5125 u84 84),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6062 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3471,(R Z7254 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R Z810 u78 78),(R Z4758 u84 84),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1646,Z5285,Z1646,Z1646⟩,⟨Z2602,(R Z6526 u52 52),Z2602,Z2602⟩,⟨Z3661,(R Z7448 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3786,Z7503,(R (R u1 Z18 1) u3 3)⟩,⟨Z879,(R Z4789 u90 90),Z879,Z879⟩,⟨(R u65 Z1701 65),(R Z5328 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6654,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R Z4074 u78 78),(R Z7736 u28 28),(R u7 Z304 7)⟩,⟨Z1108,(R Z4927 u78 78),Z1108,Z1108⟩,⟨(R u102 Z1951 102),Z5472,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2962 121),(R Z7029 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z462,(R Z4275 u90 90),Z462,Z462⟩,⟨(R Z1282 u90 90),(R Z5040 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z5680,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R u46 Z670 46),Z4562,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1553,(R Z5194 u90 90),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z6206,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3531,Z7300,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3859,(R Z7568 u28 28),Z35⟩,⟨Z924,Z4819,Z924,Z924⟩,⟨(R u102 Z1750 102),(R Z5356 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6893,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4119 u78 78),Z7798,(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),(R (R Z4951 u78 78) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1993 7),Z5515,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7063,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4322,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1376,(R Z5068 u84 84),Z1376,Z1376⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5766,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3376,Z7189,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z740 71),Z4655,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1589,Z5216,Z1589,Z1589⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨Z3589,Z7346,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3915,Z7605,(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z4847,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1791 u3 3) u43 43),(R Z5397 u90 90),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u56 Z2831 56),(R Z6915 u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4151 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1182,(R Z4973 u78 78),Z1182,Z1182⟩,⟨(R u56 Z2047 56),Z5567,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3200 126),Z7084,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u108 Z579 108),Z4374,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1430,(R Z5092 u84 84),Z1430,Z1430⟩,⟨(R u108 Z2287 108),Z5827,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3428,Z7220,Z3428,Z3428⟩⟩,⟨⟨Z782,(R Z4739 u78 78),Z782,Z782⟩,⟨(R (R Z1631 u28 28) u64 64),Z5242,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2548 121),Z6430,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7416,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4022,(R Z7692 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1067 117),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u108 Z1852 108),Z5435,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z6952,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4215,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4997 u78 78),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),Z5625,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3258 u125 125),Z7123,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z641,Z4447,Z641,Z641⟩,⟨Z1476,(R Z5136 u84 84),Z1476,Z1476⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6094 u52 52),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩,⟨⟨(R u1 Z823 1),(R Z4763 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,Z5292,Z1652,Z1652⟩,⟨(R Z2612 u118 118),(R Z6542 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3689,Z7454,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z7513,(R u65 Z22 65)⟩,⟨Z897,(R Z4794 u90 90),Z897,Z897⟩,⟨Z1715,(R Z5334 u90 90),Z1715,Z1715⟩,⟨Z2657,Z6686,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z314 7),(R Z4083 u78 78),(R Z7747 u28 28),(R u7 Z314 7)⟩,⟨Z1116,(R Z4932 u78 78),Z1116,Z1116⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5486,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7042,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4286 u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5046 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5686,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3335,(R Z7165 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z710 7),Z4583,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R Z5200 u90 90),Z1560,Z1560⟩,⟨Z2443,Z6266,Z2443,Z2443⟩,⟨Z3547,Z7309,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3864,Z7583,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z938 u3 3),Z4825,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u102 Z1755 102),(R Z5362 u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6898,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4127 u84 84) u90 90),(R Z7825 u52 52),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z4956 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2007 71),Z5525,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7069,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4332,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1384,(R (R Z5074 u84 84) u90 90),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5772,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3384,Z7194,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z748 71),Z4671,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1594,Z5223,Z1594,Z1594⟩,⟨Z2500,Z6374,Z2500,Z2500⟩,⟨Z3596,(R Z7356 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3975 u78 78),Z7615,(R u4 Z156 4)⟩,⟨(R u4 Z976 4),Z4862,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R Z5403 u90 90),Z1814,Z1814⟩,⟨Z2842,(R Z6922 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z364 71),(R Z4162 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 Z1189 56),(R Z4979 u78 78),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u102 Z2058 102),Z5576,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3211,(R Z7093 u52 52),Z3211,Z3211⟩⟩,⟨⟨(R u108 Z588 108),Z4396,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1443 u90 90),(R Z5105 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u46 Z2299 46),Z5841,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3445,Z7240,Z3445,Z3445⟩⟩,⟨⟨Z794,(R Z4745 u78 78),Z794,Z794⟩,⟨Z1637,Z5250,Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6450,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3641,(R Z7434 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4051 u78 78) u84 84),Z7698,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z4909 u78 78) u84 84),Z1079,Z1079⟩,⟨(R u108 Z1861 108),Z5442,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u57 Z2941 57),Z6964,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4226,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5014 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5631,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3291 126),(R Z7131 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z649 u78 78),Z4467,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1485,(R Z5151 u84 84),Z1485,Z1485⟩,⟨Z2404,Z6126,Z2404,Z2404⟩,⟨Z3503,(R Z7270 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z845 65),Z4769,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5301,Z1659,Z1659⟩,⟨Z2633,(R Z6566 u28 28),Z2633,Z2633⟩,⟨Z3708,Z7469,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,Z7490,(R u1 Z7 1)⟩,⟨(R u65 Z854 65),Z4776,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),(R Z5317 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2643,Z6602,Z2643,Z2643⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4058 u78 78) u90 90),Z7715,(R Z269 u38 38)⟩,⟨(R Z1099 u54 54),(R (R Z4919 u78 78) u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z1897 u53 53),Z5449,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2951 121),(R Z6990 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z436,(R Z4255 u90 90),Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z5029 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2164 108),Z5642,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3306 126),Z7145,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z656 46),Z4490,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R Z1497 u125 125),(R Z5171 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2426 u43 43),Z6166,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3517,Z7278,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3828,(R Z7525 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4803,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1736,(R Z5344 u90 90),Z1736,Z1736⟩,⟨Z2663,Z6886,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R Z4095 u78 78),(R (R Z7757 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R Z4940 u78 78) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1977,Z5494,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z7050,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z493,(R Z4307 u90 90),Z493,Z493⟩,⟨(R Z1363 u28 28),(R Z5059 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2232 107),Z5696,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3353,(R Z7178 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),Z4631,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1580,(R Z5207 u90 90),Z1580,Z1580⟩,⟨(R u46 Z2456 46),Z6318,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3566,(R Z7322 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7590 u28 28),(R u1 Z44 1)⟩,⟨Z954,Z4832,Z954,Z954⟩,⟨Z1765,(R Z5380 u90 90),Z1765,Z1765⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6906,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4135 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z4964 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7074,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4344,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1389,(R (R Z5081 u84 84) u90 90),Z1389,Z1389⟩,⟨(R u108 Z2280 108),Z5781,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3412,Z7203,Z3412,Z3412⟩⟩,⟨⟨Z761,Z4732,Z761,Z761⟩,⟨Z1603,Z5230,Z1603,Z1603⟩,⟨(R u57 Z2516 57),Z6402,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3613,Z7377,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z3986 u90 90),(R Z7647 u28 28),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1046 u53 53),Z4883,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u4 Z1831 4),Z5421,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2865 117),(R Z6936 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z387,(R Z4182 u84 84),Z387,Z387⟩,⟨(R u56 Z1198 56),(R Z4986 u78 78),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2083,Z5597,Z2083,Z2083⟩,⟨Z3242,Z7104,Z3242,Z3242⟩⟩,⟨⟨Z605,Z4420,Z605,Z605⟩,⟨Z1461,(R Z5119 u84 84),Z1461,Z1461⟩,⟨(R (R Z2342 u110 110) u125 125),Z6030,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3456,(R Z7249 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z807 u78 78),(R Z4754 u84 84),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1642,Z5271,Z1642,Z1642⟩,⟨Z2589,Z6506,Z2589,Z2589⟩,⟨Z3649,(R Z7445 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,Z7496,(R u1 Z15 1)⟩,⟨Z873,(R Z4785 u90 90),Z873,Z873⟩,⟨(R u65 Z1695 65),(R Z5322 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2647,Z6634,Z2647,Z2647⟩⟩,⟨⟨(R u102 Z289 102),(R Z4067 u78 78),(R Z7732 u52 52),(R u102 Z289 102)⟩,⟨Z1103,(R Z4923 u78 78),Z1103,Z1103⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5466,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z2956 121),Z7002,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4263 u90 90),Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z5035 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5667,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3319,Z7153,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4511,Z663,Z663⟩,⟨(R u126 Z1535 126),(R Z5181 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2433 107),(R Z6194 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3524,Z7295,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R Z7550 u52 52),(R u65 Z32 65)⟩,⟨Z918,Z4814,Z918,Z918⟩,⟨(R u102 Z1743 102),(R Z5351 u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2700,Z6890,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z324 71),(R Z4114 u78 78),Z7776,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R Z4946 u78 78) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1987 7),Z5511,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z7059,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4316,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨Z1372,(R Z5065 u84 84),Z1372,Z1372⟩,⟨(R u107 Z2241 107),Z5761,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3372,Z7183,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4650,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,Z5212,Z1584,Z1584⟩,⟨(R u108 Z2485 108),(R Z6342 u52 52),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3574,Z7334,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3886,(R (R Z7595 u28 28) u52 52),(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4841,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1788 u3 3),(R Z5392 u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6911,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4142 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u71 Z1172 71),(R Z4969 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2023 71),Z5564,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3114 108),Z7079,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z575,Z4370,Z575,Z575⟩,⟨Z1393,(R (R Z5087 u84 84) u90 90),Z1393,Z1393⟩,⟨(R u108 Z2284 108),Z5821,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3424,(R Z7213 u52 52),Z3424,Z3424⟩⟩,⟨⟨Z777,(R Z4736 u78 78),Z777,Z777⟩,⟨Z1614,Z5239,Z1614,Z1614⟩,⟨(R u121 Z2542 121),Z6418,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7404,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z4010,(R Z7689 u28 28),(R u4 (R Z166 u3 3) 4)⟩,⟨(R u117 Z1056 117),Z4893,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1847,Z5430,Z1847,Z1847⟩,⟨(R u56 Z2888 56),Z6947,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4199,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1210,(R Z4994 u78 78),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5612,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3254,(R Z7118 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z621,Z4440,Z621,Z621⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5126 u84 84),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6066,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3472,(R (R Z7255 u28 28) u52 52),Z3472,Z3472⟩⟩,⟨⟨Z811,(R Z4760 u84 84),Z811,Z811⟩,⟨Z1649,Z5286,Z1649,Z1649⟩,⟨(R Z2607 u118 118),Z6530,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3663,(R Z7450 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3787,Z7506,(R u65 Z19 65)⟩,⟨Z882,(R Z4791 u90 90),Z882,Z882⟩,⟨Z1706,(R Z5330 u90 90),Z1706,Z1706⟩,⟨Z2652,(R Z6666 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),(R Z4075 u78 78),(R (R Z7739 u28 28) u52 52),(R u7 Z305 7)⟩,⟨Z1110,(R Z4929 u78 78),Z1110,Z1110⟩,⟨(R u102 Z1954 102),Z5481,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2963 121),Z7038,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4276 u90 90),Z470,Z470⟩,⟨Z1296,(R Z5041 u78 78),Z1296,Z1296⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5681,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3326,Z7160,Z3326,Z3326⟩⟩,⟨⟨(R Z673 u30 30),Z4564,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1554,(R Z5195 u90 90),Z1554,Z1554⟩,⟨(R u107 Z2439 107),Z6214,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3534,Z7301,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3860,Z7571,(R u4 (R u1 Z36 1) 4)⟩,⟨Z926,Z4820,Z926,Z926⟩,⟨(R u102 Z1751 102),(R Z5357 u90 90),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6894,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4123 u84 84),Z7800,(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R Z4952 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1995 7),Z5520,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),Z7065,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4324,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1378,(R Z5071 u84 84),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2272 107) 108),Z5767,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3378,Z7191,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z742 71),Z4666,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z5217,Z1590,Z1590⟩,⟨(R u108 Z2497 108),(R Z6362 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3591,Z7347,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,Z7607,(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4848,Z969,Z969⟩,⟨(R u107 Z1793 107),(R Z5398 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u56 Z2832 56),Z6918,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4152 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1183,(R Z4974 u78 78),Z1183,Z1183⟩,⟨(R u56 Z2049 56),Z5570,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3203 126),Z7088,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 Z582 108),Z4383,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1439,(R Z5095 u84 84),Z1439,Z1439⟩,⟨(R u108 Z2288 108),Z5830,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3430,Z7222,Z3430,Z3430⟩⟩,⟨⟨Z783,(R Z4741 u78 78),Z783,Z783⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6438,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7418,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4023,(R Z7694 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z4906 u78 78) u84 84),Z1070,Z1070⟩,⟨(R u108 Z1855 108),Z5436,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6954,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4216,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5000 u78 78),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5626,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3259 u125 125),(R Z7126 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z644,Z4450,Z644,Z644⟩,⟨Z1478,(R Z5137 u84 84),Z1478,Z1478⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6098,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,Z7265,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z825 1),(R Z4766 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,Z5293,Z1654,Z1654⟩,⟨Z2613,(R Z6550 u28 28),Z2613,Z2613⟩,⟨Z3690,Z7461,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,Z7515,(R u65 Z23 65)⟩,⟨Z909,(R Z4797 u90 90),Z909,Z909⟩,⟨Z1726,(R Z5335 u90 90),Z1726,Z1726⟩,⟨Z2658,(R Z6702 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z4084 u78 78),(R Z7749 u28 28),(R u7 Z315 7)⟩,⟨Z1119,(R Z4936 u78 78),Z1119,Z1119⟩,⟨(R (R u102 Z1972 102) u110 110),Z5487,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4288 u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1341,(R Z5049 u78 78),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2225 107) 108),Z5687,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3339,(R Z7170 u52 52),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4587,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5201 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2444 107),(R Z6286 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3548,(R Z7310 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,(R Z7586 u52 52),(R u1 Z40 1)⟩,⟨(R Z940 u3 3),Z4826,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u102 Z1756 102),(R Z5374 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u117 Z2757 117),(R Z6899 u52 52),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4128 u84 84) u90 90),(R Z7830 u52 52),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z4958 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2010 71),Z5527,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4339,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1385,(R (R Z5075 u84 84) u90 90),Z1385,Z1385⟩,⟨(R u108 (R u107 Z2276 107) 108),Z5773,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3385,Z7195,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z749 71),Z4687,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1595,Z5225,Z1595,Z1595⟩,⟨(R Z2504 u110 110),Z6382,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3606,(R Z7357 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3976 u78 78),(R Z7616 u52 52),(R u4 Z158 4)⟩,⟨(R u4 Z982 4),Z4866,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R Z5406 u90 90),Z1818,Z1818⟩,⟨(R Z2851 u53 53),Z6923,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4163 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 Z1191 56),(R Z4981 u78 78),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u102 Z2067 102),Z5588,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3231,Z7096,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z591 108),Z4399,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5107 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2310,Z5842,Z2310,Z2310⟩,⟨Z3446,Z7241,Z3446,Z3446⟩⟩,⟨⟨Z803,(R Z4749 u78 78),Z803,Z803⟩,⟨Z1638,Z5251,Z1638,Z1638⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6486 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7437,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4052 u78 78) u84 84),Z7705,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R Z4911 u78 78) u84 84),Z1082,Z1082⟩,⟨(R Z1867 u68 68),Z5444,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u57 Z2946 57),Z6966,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4227,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z5015 u78 78),Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z5632,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3293 126),(R Z7132 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4474,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1487,(R Z5156 u84 84),Z1487,Z1487⟩,⟨Z2411,(R Z6130 u28 28),Z2411,Z2411⟩,⟨Z3505,Z7272,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z847 65),Z4770,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),Z6570,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3752,(R Z7472 u52 52),Z3752,Z3752⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37843 ok37843)
