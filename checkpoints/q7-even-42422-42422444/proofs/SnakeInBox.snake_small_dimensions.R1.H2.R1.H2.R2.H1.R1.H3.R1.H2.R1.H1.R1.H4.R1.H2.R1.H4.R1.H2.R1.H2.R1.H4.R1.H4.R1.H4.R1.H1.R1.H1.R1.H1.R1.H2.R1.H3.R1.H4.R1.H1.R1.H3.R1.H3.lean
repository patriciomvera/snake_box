import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s34218 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886040640) (lf 891803991590617126) (lf 90117)) (node (lf 56628003282983) (lf 16643981366) (lf 56628003282983) (lf 56628003282983)) (node (lf 121509793849541) (lf 1103458883646619656) (lf 121509793849541) (lf 121509793849541)) (node (lf 1693419988264583256) (lf 747672310840082440) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 7379382255801213173892) (lf 1008922873824018516) (lf 999907975236354118) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (node (lf 16577716423) (lf 134702523645972) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 693631314334793740) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 8265096191712208519192) (lf 10403111059) (lf 10403111059)) (node (lf 105565801365676) (lf 9150449853951027707962) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510338137) (lf 1103490771497566246) (lf 6510338137) (lf 6510338137)) (node (lf 3490121) (lf 7305658332095684329492) (lf 3490121) (lf 3490121))) (node (node (lf 1302559) (lf 1144042956669141032) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9371900862525073948744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1126029114627145898) (lf 138001997742150) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3219847) (lf 7453250302382673575962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 15301640203) (lf 891806190613872682) (lf 1204359)) (node (lf 26940786647049) (lf 12885639232) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827023) (lf 138001058430984) (lf 1827023) (lf 1827023)) (node (lf 2007261) (lf 891813890416492552) (lf 2007261) (lf 2007261))) (node (node (lf 95117487743109) (lf 1144050654123114616) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215841098488869093392) (lf 105559156588598) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 134702523662358) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 765688908372852748) (lf 3309863) (lf 3309863))) (node (node (lf 116558232961156) (lf 1035922479140667432) (lf 116558232961156) (lf 116558232961156)) (node (lf 140200551866527) (lf 1053944574500356154) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 138000118513706) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 7453340371076686266388) (lf 3391835) (lf 3391835))) (node (node (lf 14966841503) (lf 1026915279751790636) (lf 14966841503) (lf 14966841503)) (node (lf 15503794375) (lf 9150620998433449492552) (lf 15503794375) (lf 15503794375)) (node (lf 13503584176538181550126) (lf 7231754255613330292744) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 9060024331) (lf 84669778034714) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 2483134469) (lf 116557292929078) (lf 111056580591664) (lf 2483134469)) (node (lf 129204227498147) (lf 116561923440716) (lf 129204227498147) (lf 129204227498147)) (node (lf 1646737) (lf 1130484879725854732) (lf 1646737) (lf 1646737)) (node (lf 3162371) (lf 909801897425715208) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 112160387203096) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 954875276826345526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810525) (lf 1130512368456482842) (lf 1810525) (lf 1810525)) (node (lf 3260721) (lf 7453376395475658784780) (lf 3260721) (lf 3260721))) (node (node (lf 5972893719) (lf 17046683688) (lf 5972893719) (lf 5972893719)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 16845226032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 738672808166719510) (lf 3457381) (lf 3457381))) (node (node (lf 3422904355) (lf 9150485875051465343020) (lf 3422904355) (lf 3422904355)) (node (lf 13490512009) (lf 8634103159368411021388) (lf 13490512009) (lf 13490512009)) (node (lf 2056439) (lf 5682272789415183171592) (lf 2056439) (lf 2056439)) (node (lf 94560953106439) (lf 891813892295540772) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 73735) (lf 1116998269764829248) (lf 7453376422963449479230) (lf 73735)) (node (lf 59926672416781) (lf 15301640282) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133264076869) (lf 1130507969470382092) (lf 51133264076869) (lf 51133264076869)) (node (lf 3293449) (lf 8191020978444014092300) (lf 3293449) (lf 3293449))) (node (node (lf 139277) (lf 1116976278525100056) (lf 139277) (lf 139277)) (node (lf 11585104751532957843482) (lf 1144037459110920246) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825498701915) (lf 1103489671851704356) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 828747003763834900) (lf 3350935) (lf 3350935))) (node (node (lf 3959676955) (lf 1053952271081603112) (lf 3959676955) (lf 3959676955)) (node (lf 15235375299) (lf 9371999937318829768768) (lf 15235375299) (lf 15235375299)) (node (lf 2040009) (lf 1130525565012131902) (lf 2040009) (lf 2040009)) (node (lf 3342703) (lf 891795195497594902) (lf 3342703) (lf 3342703))) (node (node (lf 55528357437477) (lf 9150593961442522431532) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 1053968763756265562) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007253) (lf 693629115311538184) (lf 2007253) (lf 2007253)) (node (lf 128652189450280) (lf 891803990382477350) (lf 128652189450280) (lf 128652189450280))))) (node (node (node (node (lf 155659) (lf 13691347020) (lf 8191264187117543702566) (lf 155659)) (node (lf 88859811084653856798556166) (lf 112162668904506) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758931085) (lf 1103464381204840456) (lf 13758931085) (lf 13758931085)) (node (lf 1040507) (lf 7231889363602151653384) (lf 1040507) (lf 1040507))) (node (node (lf 1138699) (lf 123154631229530) (lf 111058057101386) (lf 1138699)) (node (lf 7449468971) (lf 864793387331960886) (lf 7449468971) (lf 7449468971)) (node (lf 135254830104774) (lf 1103490770289606676) (lf 135254830104774) (lf 135254830104774)) (node (lf 3473693) (lf 7453223273088327909388) (lf 3473693) (lf 3473693))) (node (node (lf 14161240211) (lf 1116976278525394968) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 900822186095870010) (lf 69823350956087) (lf 69823350956087)) (node (lf 1859683) (lf 134701315194918) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 765693303735009300) (lf 3391821) (lf 3391821))) (node (node (lf 778271) (lf 109962706092076) (lf 778271) (lf 778271)) (node (lf 7822338331541218279556) (lf 1117002666804461640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693645) (lf 138002266177610) (lf 7315693645) (lf 7315693645)) (node (lf 3441021) (lf 84668301312026) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335435) (lf 15435874315) (lf 108863999754288) (lf 1335435)) (node (lf 1333091880732491784) (lf 128655746220096) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13893214409) (lf 1130511267736879112) (lf 13893214409) (lf 13893214409)) (node (lf 2089087) (lf 7231979435594699227144) (lf 2089087) (lf 2089087))) (node (node (lf 918813498284261508) (lf 1116976278524985368) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959873587) (lf 1053947873035026486) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210304249880) (lf 1130512368188047382) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3457321) (lf 76971719917580) (lf 3457321) (lf 3457321))) (node (node (lf 10256524826167014998022) (lf 442408) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 9371810785588751483038) (lf 9371981919621785370682) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13134604253569890156580) (lf 16845832240) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3539291) (lf 882786896731209748) (lf 3539291) (lf 3539291))) (node (node (lf 532505) (lf 8264979109117012951084) (lf 532505) (lf 532505)) (node (lf 8486430125394151096454) (lf 954875277229064268) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974899) (lf 630578722004631560) (lf 974899) (lf 974899)) (node (lf 10201686040) (lf 7453232293481722200100) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 4630814725) (lf 123154631229494) (lf 104465953390654) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 126457528238156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107603027) (lf 1130488178260787212) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 5534689831825006821388) (lf 3227907) (lf 3227907))) (node (node (lf 1302667) (lf 125354526933016) (lf 1302667) (lf 1302667)) (node (lf 136902151184537) (lf 1117004865827602486) (lf 136902151184537) (lf 136902151184537)) (node (lf 761947) (lf 137999044771866) (lf 761947) (lf 761947)) (node (lf 3424567) (lf 76973196640268) (lf 3424567) (lf 3424567))) (node (node (lf 48929945329673) (lf 954865381221548072) (lf 48929945329673) (lf 48929945329673)) (node (lf 5570617411) (lf 8486457142587358347328) (lf 5570617411) (lf 5570617411)) (node (lf 15504007335) (lf 138001998348358) (lf 15504007335) (lf 15504007335)) (node (lf 3408231) (lf 765694403246637078) (lf 3408231) (lf 3408231))) (node (node (lf 11476967587) (lf 9150503889449974857772) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 9150639015030982262860) (lf 13490495625) (lf 13490495625)) (node (lf 2056419) (lf 828744803935240200) (lf 2056419) (lf 2056419)) (node (lf 1105960) (lf 7453367401470543560740) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 8191264200311683235902) (lf 1122439)) (node (lf 103915460059301) (lf 17046683738) (lf 103915460059301) (lf 103915460059301)) (node (lf 102762974726248130400632852) (lf 1130512367516958732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3244301) (lf 675616913140924428) (lf 3244301) (lf 3244301))) (node (node (lf 401425) (lf 8412580072309605793816) (lf 401425) (lf 401425)) (node (lf 103916399583387) (lf 1144040757645852726) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393756454942) (lf 1130525563267301412) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522881) (lf 7453178241490100633620) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 1008918473160097832) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505183301) (lf 8265060189303468556360) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030211084331) (lf 1103492972534120516) (lf 61030211084331) (lf 61030211084331)) (node (lf 3424627) (lf 828752501724708890) (lf 3424627) (lf 3424627))) (node (node (lf 10773348921001831055364) (lf 9371972904725949218860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 9150612004428334268512) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 828752500516749320) (lf 8121147447) (lf 8121147447)) (node (lf 139646432772107) (lf 882806693175001126) (lf 139646432772107) (lf 139646432772107))))) (node (node (node (node (lf 548883) (lf 737291) (lf 891806189405732906) (lf 548883)) (node (lf 95668720124038) (lf 125356808634426) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (node (lf 2089211) (lf 101164196954120) (lf 2089211) (lf 2089211))) (node (node (lf 614411) (lf 139647305891930) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 1008908577555300406) (lf 11745452199) (lf 11745452199)) (node (lf 135254830006422) (lf 137998642118676) (lf 135254830006422) (lf 135254830006422)) (node (lf 3244321) (lf 7231871351402665394188) (lf 3244321) (lf 3244321))) (node (node (lf 5704425491) (lf 11543085096) (lf 5704425491) (lf 5704425491)) (node (lf 96114251527134608856825886) (lf 9150485882748046737466) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 138000118186026) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 882786895388868628) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 123156845821996) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 8634085142770878251080) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 5460866824533992112136) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 101165405241370) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597603) (lf 16644104312) (lf 909831583300042800) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 116561655005256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1843407) (lf 134699301928968) (lf 1843407) (lf 1843407)) (node (lf 14093884496544902529118) (lf 7305793433487435923464) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 253969) (lf 7527046284777389129752) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 954873077803057206) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 1130525562327777302) (lf 51133398212635) (lf 51133398212635)) (node (lf 3244331) (lf 909828289194442764) (lf 3244331) (lf 3244331))) (node (node (lf 10268893331) (lf 13690830888) (lf 10268893331) (lf 10268893331)) (node (lf 4362592305) (lf 900825484630753344) (lf 4362592305) (lf 4362592305)) (node (lf 15369789605) (lf 138001863180336) (lf 15369789605) (lf 15369789605)) (node (lf 3342687) (lf 909808495971876884) (lf 3342687) (lf 3342687))) (node (node (lf 794689) (lf 8633941012189639344172) (lf 794689) (lf 794689)) (node (lf 48933166964745) (lf 8634031101774372962380) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 6124985639985762959368) (lf 811059) (lf 811059)) (node (lf 918817895927611416) (lf 7453250307880231714852) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221568645) (lf 864793387331960843) (lf 108863999901766) (lf 13221568645)) (node (lf 1417261) (lf 14227816532) (lf 1417261) (lf 1417261)) (node (lf 6107586579) (lf 1103473177566429196) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 6272559594774731063308) (lf 3350935) (lf 3350935))) (node (node (lf 1433735) (lf 139648178307096) (lf 1433735) (lf 1433735)) (node (lf 16644513944) (lf 1053958868151468086) (lf 16644513944) (lf 16644513944)) (node (lf 6241820749) (lf 1130494776941264932) (lf 6241820749) (lf 6241820749)) (node (lf 3391803) (lf 7010438369321756573716) (lf 3391803) (lf 3391803))) (node (node (lf 101715094462601) (lf 1144016568389681192) (lf 101715094462601) (lf 101715094462601)) (node (lf 13356277955) (lf 1144019866924826688) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 138003608961118) (lf 1892581) (lf 1892581)) (node (lf 3539303) (lf 82469278056470) (lf 3539303) (lf 3539303))) (node (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 58829979623499) (lf 8486529211176512684116) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763)) (node (lf 102263641554984) (lf 891802892078989348) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 1122313) (lf 1008916277022687304) (lf 8191246189211708604484) (lf 1122313)) (node (lf 103365704237220) (lf 136354475212896) (lf 103365704237220) (lf 103365704237220)) (node (lf 1098999269653364932) (lf 137998105427980) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 900803494398197784) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 7379562422871689527354) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114603743) (lf 137999849750566) (lf 17114603743) (lf 17114603743)) (node (lf 3342661) (lf 738671705970737172) (lf 3342661) (lf 3342661))) (node (node (lf 837756402512576650) (lf 126450683035688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926090784102505085681668) (lf 9150503904843137646664) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133265261609034) (lf 1130525565414785092) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375481) (lf 828753601236353050) (lf 3375481) (lf 3375481))) (node (node (lf 125355869642914) (lf 13422362678) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285601153092) (lf 137998105485324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 17114800375) (lf 738665111585325064) (lf 17114800375) (lf 17114800375)) (node (lf 1053936879865249836) (lf 999900283486847014) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 1138821) (lf 15033171979) (lf 7453340383171314171946) (lf 1138821)) (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 1130496974085505032) (lf 7449731143) (lf 7449731143)) (node (lf 893021) (lf 74772696662024) (lf 893021) (lf 893021))) (node (node (lf 1663115) (lf 1117015862219309152) (lf 1663115) (lf 1663115)) (node (lf 35737416622121) (lf 1116994970222805046) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332377) (lf 1130493676490096662) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162407) (lf 747674511339733004) (lf 3162407) (lf 3162407))) (node (node (lf 83572884127876) (lf 954857684640038952) (lf 83572884127876) (lf 83572884127876)) (node (lf 140200686117051) (lf 8265096210403906191418) (lf 140200686117051) (lf 140200686117051)) (node (lf 15772475619) (lf 1130512369530224682) (lf 15772475619) (lf 15772475619)) (node (lf 3178841) (lf 81371242823700) (lf 3178841) (lf 3178841))) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 8634103157169387765832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291503) (lf 6124949611188743929864) (lf 69826438291503) (lf 69826438291503)) (node (lf 3473791) (lf 882790195266093082) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1409359877) (lf 105557411676171) (lf 909835981346619440) (lf 1409359877)) (node (lf 96218878664867) (lf 126457259802696) (lf 96218878664867) (lf 96218878664867)) (node (lf 1843405) (lf 137997836992520) (lf 1843405) (lf 1843405)) (node (lf 140204511772894) (lf 7453376393276635529224) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 647199) (lf 10200989720) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 1035937872303685686) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1130496975293464602) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522861) (lf 855760900920426508) (lf 3522861) (lf 3522861))) (node (node (lf 1677910037) (lf 15301640232) (lf 1677910037) (lf 1677910037)) (node (lf 106115624304824) (lf 9150485886046581620800) (lf 106115624304824) (lf 106115624304824)) (node (lf 61029808365607) (lf 16442392624) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 693636811892932630) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 900814489514475564) (lf 1335331) (lf 1335331)) (node (lf 1477229061188648968) (lf 8412724216084984234060) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2056437) (lf 7231790284410349322248) (lf 2056437) (lf 2056437)) (node (lf 1026904286984699928) (lf 891802890870849572) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 11074183301) (lf 1053944576715079738) (lf 12348932184) (lf 11074183301)) (node (lf 24741897609229) (lf 128657088397396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728707) (lf 134699570036748) (lf 1728707) (lf 1728707)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 83568923951128) (lf 1695919) (lf 1695919)) (node (lf 34638576050203) (lf 128649974726710) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 134702523777060) (lf 15101305037) (lf 15101305037)) (node (lf 3522875) (lf 675621315348185108) (lf 3522875) (lf 3522875))) (node (node (lf 828746454143238280) (lf 918844280247222312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 16711999689) (lf 1130512370872401982) (lf 16711999689) (lf 16711999689)) (node (lf 3457387) (lf 7453340372176197894166) (lf 3457387) (lf 3457387))) (node (node (lf 8338730055520019054755) (lf 1116987273641672748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 9150621005030519259220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958565) (lf 6125012661583527231496) (lf 958565) (lf 958565)) (node (lf 116557292929064) (lf 828755801064947750) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 79791760533807327459983364) (lf 1144024265575612488) (lf 999906876798517316) (lf 79791760533807327459983364)) (node (lf 103365704188044) (lf 136354743648356) (lf 103365704188044) (lf 103365704188044)) (node (lf 1098999269653250196) (lf 1130493676355878932) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162391) (lf 7010456379322219577356) (lf 3162391) (lf 3162391))) (node (node (lf 10134659219) (lf 9371846792941266337816) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 8265006138411358617658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 1103486373450989606) (lf 17114587343) (lf 17114587343)) (node (lf 3293511) (lf 6272640663966070390804) (lf 3293511) (lf 3293511))) (node (node (lf 1812111373) (lf 1026943867054456872) (lf 1812111373) (lf 1812111373)) (node (lf 117111747322053) (lf 8412670170690432434248) (lf 117111747322053) (lf 117111747322053)) (node (lf 129207851638955) (lf 1130514570432561222) (lf 129207851638955) (lf 129207851638955)) (node (lf 3473785) (lf 747682207921127450) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642884) (lf 15033172022) (lf 125355869642884) (lf 125355869642884)) (node (lf 12249124504285601103884) (lf 138001460928574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2023655) (lf 7010510420318724866056) (lf 2023655) (lf 2023655)) (node (lf 12482723851) (lf 7305793449980110340134) (lf 12482723851) (lf 12482723851)))))) (node (node (node (node (node (lf 155653) (lf 13422878792) (lf 8191246172719034187814) (lf 155653)) (node (lf 56628540153895) (lf 17046683702) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 1130480481410842632) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307144792) (lf 747672312316477448) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 900799099506311300) (lf 1035944471588290644) (lf 108859033845830) (lf 900799099506311300)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (node (lf 14966907031) (lf 1103486372243030036) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 6125057699778824273932) (lf 3326231) (lf 3326231))) (node (node (lf 12013723795) (lf 8412670144302153367576) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9371810782835944980538) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 1130512369261789222) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3195211) (lf 7453232284685629177876) (lf 3195211) (lf 3195211))) (node (node (lf 253979) (lf 11543167020) (lf 253979) (lf 253979)) (node (lf 117111747289221) (lf 1008916274136957000) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315742821) (lf 134703731114058) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 765696604954247194) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335431) (lf 15301959780) (lf 909820589123387434) (lf 1335431)) (node (lf 1333091880732508196) (lf 123158187999296) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 1103486371437723656) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 909828288926007304) (lf 2007229) (lf 2007229))) (node (node (lf 112711552868493) (lf 774702701744554008) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681342992) (lf 1008911876090232886) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287234073) (lf 1130507970141470742) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326247) (lf 101164465389580) (lf 3326247) (lf 3326247))) (node (node (lf 116558434312324) (lf 1053936877918584872) (lf 116558434312324) (lf 116558434312324)) (node (lf 864796144299262110) (lf 1144016568389943354) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 59930162520133) (lf 1130525563669954602) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440987) (lf 855765298966937620) (lf 3440987) (lf 3440987))) (node (node (lf 253977) (lf 1053936877918666796) (lf 253977) (lf 253977)) (node (lf 13893165251) (lf 9371981927318366765128) (lf 13893165251) (lf 13893165251)) (node (lf 1007735) (lf 7305541231908302716936) (lf 1007735) (lf 1007735)) (node (lf 83571943735320) (lf 828753601907441700) (lf 83571943735320) (lf 83571943735320)))) (node (node (node (lf 4630618117) (lf 116557561364534) (lf 882809992917844030) (lf 4630618117)) (node (lf 129205167038635) (lf 13690945612) (lf 129205167038635) (lf 129205167038635)) (node (lf 1843345) (lf 1103464381473275916) (lf 1843345) (lf 1843345)) (node (lf 3187075) (lf 8191264170624869285896) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 116558433779736) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 112156226453558) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321755) (lf 1130514567479771162) (lf 6510321755) (lf 6510321755)) (node (lf 3309873) (lf 891789697939456012) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 102258474139688) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 9150503900445091135552) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 134702926594110) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 828753600967917590) (lf 3506533) (lf 3506533))) (node (node (lf 6644129827) (lf 8265060173910305767468) (lf 6644129827) (lf 6644129827)) (node (lf 13490512009) (lf 9150611993433217990732) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 6051207670890045292552) (lf 2023651) (lf 2023651)) (node (lf 94567060045864) (lf 101166076510244) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 188423) (lf 1116998270033264704) (lf 891817185730150462) (lf 188423)) (node (lf 59926403915789) (lf 15435874394) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133264076821) (lf 1103489670241091596) (lf 51133264076821) (lf 51133264076821)) (node (lf 3326217) (lf 666609718046916620) (lf 3326217) (lf 3326217))) (node (node (lf 3288473613) (lf 1143997876691976216) (lf 3288473613) (lf 3288473613)) (node (lf 11585104749883086422042) (lf 1035953265466703926) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825498701903) (lf 1130512369127571492) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375425) (lf 7010456383720266088468) (lf 3375425) (lf 3375425))) (node (node (lf 3959644179) (lf 1117002666804314152) (lf 3959644179) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 9372062987713613070400) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136354878750920) (lf 138001460871230) (lf 136354878750920) (lf 136354878750920)) (node (lf 3482023) (lf 6125057707475405668378) (lf 3482023) (lf 3482023))) (node (node (lf 55528088969221) (lf 8486529189186280128556) (lf 55528088969221) (lf 55528088969221)) (node (lf 1053955576194228362) (lf 1144040757645852762) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543)) (node (lf 136348502523944) (lf 909818389160394790) (lf 136348502523944) (lf 136348502523944))))) (node (node (node (node (lf 286731) (lf 14228185172) (lf 909818391576526886) (lf 286731)) (node (lf 88859811120685952419553286) (lf 116560715481146) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14832738445) (lf 1130485978969063432) (lf 14832738445) (lf 14832738445)) (node (lf 1007723) (lf 7305676339897124077576) (lf 1007723) (lf 1007723))) (node (node (lf 106507) (lf 128652189450330) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 900822184887795766) (lf 4228243495) (lf 4228243495)) (node (lf 122059885166742) (lf 1130512368053829652) (lf 122059885166742) (lf 122059885166742)) (node (lf 3522845) (lf 738667310608580620) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 8412724187497681911832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956063) (lf 8265042167208377647162) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 137999850078246) (lf 6913040483) (lf 6913040483)) (node (lf 3457357) (lf 7231889370199221420052) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 112161729380396) (lf 2080595991) (lf 2080595991)) (node (lf 8412634141899923931268) (lf 1144024264971337800) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693613) (lf 16442572888) (lf 7315693613) (lf 7315693613)) (node (lf 3473789) (lf 855785094605422618) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597579) (lf 15704580202) (lf 111063023042608) (lf 1597579)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 15101190349) (lf 1130512367248523272) (lf 15101190349) (lf 15101190349)) (node (lf 69826975227999) (lf 7305766411889671651336) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7527046280383705464964) (lf 1143997876691861528) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3691405347) (lf 1116998268757737526) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987481624) (lf 1130514567211335702) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3522857) (lf 855785093665898508) (lf 3522857) (lf 3522857))) (node (node (lf 10256632912558071889926) (lf 12482723880) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1144019871287591070) (lf 9371999934020294885434) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 107598678076771388835266596) (lf 134702925594672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162463) (lf 882786898207604756) (lf 3162463) (lf 3162463))) (node (node (lf 794649) (lf 8633913990591875072044) (lf 794649) (lf 794649)) (node (lf 1646665) (lf 8265096220299510841420) (lf 1646665) (lf 1646665)) (node (lf 1007715) (lf 5534689829625983565832) (lf 1007715) (lf 1007715)) (node (lf 83571943850008) (lf 747687704002871332) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 9463472261) (lf 125351036895243) (lf 891820490707484740) (lf 9463472261)) (node (lf 8633913991695816810634) (lf 128656551526476) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5704933443) (lf 1103472078054785036) (lf 5704933443) (lf 5704933443)) (node (lf 3252619) (lf 5682263784414951669772) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 126454038577176) (lf 1433739) (lf 1433739)) (node (lf 12886417560) (lf 1008922871206674486) (lf 12886417560) (lf 12886417560)) (node (lf 6510321749) (lf 1130525562596212762) (lf 6510321749) (lf 6510321749)) (node (lf 3473719) (lf 6124994653782087483412) (lf 3473719) (lf 3473719))) (node (node (lf 5972893705) (lf 102260621656104) (lf 5972893705) (lf 5972893705)) (node (lf 6644359235) (lf 8634031095177303195712) (lf 6644359235) (lf 6644359235)) (node (lf 16577781959) (lf 138002266783818) (lf 16577781959) (lf 16577781959)) (node (lf 3424615) (lf 7453250300183650320406) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 9371864818334892130348) (lf 12013838499) (lf 12013838499)) (node (lf 1646729) (lf 1008922871206723668) (lf 1646729) (lf 1646729)) (node (lf 2056403) (lf 7010438362724686807048) (lf 2056403) (lf 2056403)) (node (lf 327691) (lf 882795692824231972) (lf 327691) (lf 327691)))) (node (node (node (lf 1237127) (lf 954873081494143048) (lf 999903578263633982) (lf 1237127)) (node (lf 95119232770189) (lf 125359358771296) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1130514566540247052) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3293453) (lf 7453160222693544607756) (lf 3293453) (lf 3293453))) (node (node (lf 9731940489) (lf 9150449835259330035736) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276715) (lf 1117021358502264886) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913288357932668928030) (lf 137999716040740) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3547567) (lf 693635712381304852) (lf 3547567) (lf 3547567))) (node (node (lf 86871821664394) (lf 1026932871938015272) (lf 86871821664394) (lf 86871821664394)) (node (lf 55531042054213) (lf 8412634141893413404744) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076801099) (lf 1130514570298343492) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473779) (lf 7305649328194964455450) (lf 3473779) (lf 3473779))) (node (node (lf 125905692565667) (lf 9371999926323713490988) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928551710789) (lf 9372063005305799114848) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523800679) (lf 7231862342004387381256) (lf 8523800679) (lf 8523800679)) (node (lf 11543085067) (lf 891813892429758502) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548899) (lf 1138778) (lf 909820588183650346) (lf 548899)) (node (lf 1035923583015338118) (lf 126456320278586) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 1130493675550572552) (lf 6375989323) (lf 6375989323)) (node (lf 2056427) (lf 882780298319101960) (lf 2056427) (lf 2056427))) (node (node (lf 1155211) (lf 1026943867054456839) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 1026922976333217846) (lf 12819226795) (lf 12819226795)) (node (lf 1108007568218308758) (lf 1130525562193559572) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3277089) (lf 7305658327697637818380) (lf 3277089) (lf 3277089))) (node (node (lf 5704458261) (lf 837764092583575592) (lf 5704458261) (lf 5704458261)) (node (lf 96114251522628260181950494) (lf 9371846811632964010042) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772459235) (lf 134702523826218) (lf 15772459235) (lf 15772459235)) (node (lf 3424597) (lf 891794094777827348) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 125355869110316) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 9150593976835685220424) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076833839) (lf 5534653800828964536328) (lf 61030076833839) (lf 61030076833839)) (node (lf 3383707) (lf 7453340374375221149722) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 16643981323) (lf 891820483057057840) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 13422510152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101173961) (lf 137997836812296) (lf 15101173961) (lf 15101173961)) (node (lf 14093884496544902529086) (lf 882780299661443080) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 647185) (lf 7822194189957278826520) (lf 647185) (lf 647185)) (node (lf 102266595197074) (lf 109957203165238) (lf 102266595197074) (lf 102266595197074)) (node (lf 52232909905947) (lf 137998776516630) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 101164465717260) (lf 3309867) (lf 3309867))) (node (node (lf 10671562903) (lf 14227767336) (lf 10671562903) (lf 10671562903)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 134703462531120) (lf 15369543845) (lf 15369543845)) (node (lf 3408225) (lf 81371243151380) (lf 3408225) (lf 3408225))) (node (node (lf 4362280977) (lf 9371810775139363586092) (lf 4362280977) (lf 4362280977)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 666607514862911496) (lf 679987) (lf 679987)) (node (lf 954846692946640920) (lf 765702102512386084) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000375941) (lf 102263641817146) (lf 108864000081990) (lf 10000375941)) (node (lf 26941055131685) (lf 123159530176596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 1130494775330652172) (lf 1745107) (lf 1745107)) (node (lf 3449251) (lf 666609713886167052) (lf 3449251) (lf 3449251))) (node (node (lf 1695879) (lf 900803493190090776) (lf 1695879) (lf 1695879)) (node (lf 136352328261784) (lf 1144030862041055286) (lf 136352328261784) (lf 136352328261784)) (node (lf 761941) (lf 1130496975964553252) (lf 761941) (lf 761941)) (node (lf 3440955) (lf 7231799298206673846292) (lf 3440955) (lf 3440955))) (node (node (lf 101715094446217) (lf 105559156588584) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 16711999717) (lf 16443179118) (lf 16711999717) (lf 16711999717)) (node (lf 3359083) (lf 891813891356016662) (lf 3359083) (lf 3359083))) (node (node (lf 15235080355) (lf 1008900880974168108) (lf 15235080355) (lf 15235080355)) (node (lf 58829979639883) (lf 8634103163766457532500) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 675614716802023432) (lf 1728691) (lf 1728691)) (node (lf 105562176487464) (lf 8191246171619522560036) (lf 105562176487464) (lf 105562176487464)))) (node (node (node (lf 40134926016521) (lf 1035937874518523976) (lf 891820485741428804) (lf 40134926016521)) (node (lf 95119165653132) (lf 139653010145376) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098999269653364884) (lf 1130485979774369812) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3260687) (lf 6272586616372495335436) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 7527136375461634375738) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321375) (lf 134702523793446) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 7231862348601457147924) (lf 3162439) (lf 3162439))) (node (node (lf 221205) (lf 128649974726696) (lf 221205) (lf 221205)) (node (lf 97926681079912863791333380) (lf 9371864833728054919240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288176133265261609002) (lf 134703328641092) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408249) (lf 7305658335394219212826) (lf 3408249) (lf 3408249))) (node (node (lf 1026915284114751620) (lf 13690830902) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249052438445024641036) (lf 137999716098084) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2040055) (lf 738665113061720072) (lf 2040055) (lf 2040055)) (node (lf 1116987274916986924) (lf 101166210727974) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 15033524320) (lf 7305793452179133595690) (lf 1204357)) (node (lf 26940786663461) (lf 109964048269376) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 134699301601288) (lf 7449862223) (lf 7449862223)) (node (lf 1711434936395595868) (lf 74774173057032) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 1144016568389681206) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 1130494776001740822) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211559) (lf 828755799320117260) (lf 3211559) (lf 3211559))) (node (node (lf 954846693886673028) (lf 94564040146984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200686117039) (lf 8412670162993851039802) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 1103492970789290026) (lf 15772442819) (lf 15772442819)) (node (lf 3277145) (lf 855785094202769428) (lf 3277145) (lf 3277145))) (node (node (lf 14966579355) (lf 139649520484396) (lf 14966579355) (lf 14966579355)) (node (lf 12027736542807803314182) (lf 9150611991234194735176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13503584176538450182190) (lf 6272523563778688778248) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3506559) (lf 7453376403172240179226) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483101701) (lf 105562444922934) (lf 108857557303344) (lf 2483101701)) (node (lf 102816082665643) (lf 128656283091016) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101173905) (lf 666609718516678668) (lf 15101173905) (lf 15101173905)) (node (lf 140204511772862) (lf 891787498916200456) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 647215) (lf 102264782405656) (lf 647215) (lf 647215)) (node (lf 65425170161703) (lf 1053952271081603126) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961242) (lf 137999044444186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178801) (lf 7305793435686459179020) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 15435874344) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953567420) (lf 9371846814931498893376) (lf 12953567420) (lf 12953567420)) (node (lf 65428391780391) (lf 16845045808) (lf 65428391780391) (lf 65428391780391)) (node (lf 3375461) (lf 6272631657866327261206) (lf 3375461) (lf 3375461))) (node (node (lf 2617548835) (lf 8265042159511796252716) (lf 2617548835) (lf 2617548835)) (node (lf 13490512069) (lf 8634085144969901506636) (lf 13490512069) (lf 13490512069)) (node (lf 2007267) (lf 7305577260705321746440) (lf 2007267) (lf 2007267)) (node (lf 1035911486239457304) (lf 909817289648767012) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221666949) (lf 1116994971498381370) (lf 7305793463174249873470) (lf 13221666949)) (node (lf 59926403964965) (lf 136353669906516) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 137998104920076) (lf 1728659) (lf 1728659)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 1008889885857595416) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 32439015923739) (lf 139646433181750) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832804045) (lf 138001058660388) (lf 14832804045) (lf 14832804045)) (node (lf 3211583) (lf 6051225691885624573972) (lf 3211583) (lf 3211583))) (node (node (lf 101165338640520) (lf 954873077803057192) (lf 101165338640520) (lf 101165338640520)) (node (lf 14161600707) (lf 9150611986836148224064) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 1130514569895690302) (lf 2040037) (lf 2040037)) (node (lf 3162479) (lf 855766398478565398) (lf 3162479) (lf 3162479))) (node (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 9150639019429028773972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958549) (lf 693629112627183624) (lf 958549) (lf 958549)) (node (lf 123154362794024) (lf 7453250308979743342630) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 79791760605864921497911300) (lf 1144024265844047944) (lf 909835982286176326) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (node (lf 14967005383) (lf 1130494775867523092) (lf 14967005383) (lf 14967005383)) (node (lf 3211543) (lf 7231817308207136849932) (lf 3211543) (lf 3211543))) (node (node (lf 10403094675) (lf 7822338305145354944536) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 8412580091001303466042) (lf 12953559227) (lf 12953559227)) (node (lf 17114587295) (lf 1130507971215212582) (lf 17114587295) (lf 17114587295)) (node (lf 3342663) (lf 747678905225494548) (lf 3342663) (lf 3342663))) (node (node (lf 172045) (lf 1117015860944044072) (lf 172045) (lf 172045)) (node (lf 125907840344261) (lf 8486457146985404858440) (lf 125907840344261) (lf 125907840344261)) (node (lf 137454725906634) (lf 134703462678598) (lf 137454725906634) (lf 137454725906634)) (node (lf 3506553) (lf 765696602269892634) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 15301640246) (lf 1368103) (lf 1368103)) (node (lf 13758980293) (lf 138002266234954) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 7231871349203642138632) (lf 2039929) (lf 2039929)) (node (lf 12483387450) (lf 7453367402570055188518) (lf 12483387450) (lf 12483387450)))))) (node (node (node (node (node (lf 286725) (lf 13422911560) (lf 891803993067012134) (lf 286725)) (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 1103463281693196296) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905708437688) (lf 765686706665242632) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 900803497552822404) (lf 1117009264881107028) (lf 999907976310145094) (lf 900803497552822404)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (node (lf 16577716375) (lf 1130507970007253012) (lf 16577716375) (lf 16577716375)) (node (lf 3195163) (lf 828752500785184780) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 8634031073187070640152) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 7527172404258653405242) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 1103492970520854566) (lf 15101321437) (lf 15101321437)) (node (lf 3293515) (lf 747678907909849108) (lf 3293515) (lf 3293515))) (node (node (lf 253975) (lf 102266124582956) (lf 253975) (lf 253975)) (node (lf 125908377182341) (lf 1026930672914874440) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742797) (lf 138002265997386) (lf 7315742797) (lf 7315742797)) (node (lf 3391869) (lf 891797393312710682) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597575) (lf 15435874311) (lf 8191264189316566958122) (lf 1597575)) (node (lf 1333088032240467976) (lf 125357211287616) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 1130507969201946632) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 101164197281800) (lf 1810621) (lf 1810621))) (node (node (lf 112711552835717) (lf 10200875032) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132681310224) (lf 1026926274868150326) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526963769369) (lf 1103489670912180246) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408169) (lf 891789696731316236) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 1116987273641295912) (lf 1237015) (lf 1237015)) (node (lf 1144019871287689390) (lf 9371954898024021098554) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 13134604257418382426180) (lf 138000118693930) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473755) (lf 7305793440084505690132) (lf 3473755) (lf 3473755))) (node (node (lf 532511) (lf 7084387488397454164012) (lf 532511) (lf 532511)) (node (lf 15503777987) (lf 9150639012831959007304) (lf 15503777987) (lf 15503777987)) (node (lf 974947) (lf 7453115184498247565320) (lf 974947) (lf 974947)) (node (lf 83565568262155) (lf 7231871364596804927524) (lf 83565568262155) (lf 83565568262155)))) (node (node (node (lf 2483200005) (lf 9328869430) (lf 891817192172601406) (lf 2483200005)) (node (lf 129205167022243) (lf 123158993305676) (lf 129205167022243) (lf 129205167022243)) (node (lf 1008919579920498832) (lf 1130485979237498892) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3195139) (lf 999873890375893000) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 10201284632) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 1008918473160097846) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241869909) (lf 84670247796762) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 909804096448970764) (lf 3359031) (lf 3359031))) (node (node (lf 1677893641) (lf 125351036895272) (lf 1677893641) (lf 1677893641)) (node (lf 5033730115) (lf 954868680159297600) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012120989734) (lf 134703329247300) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3539301) (lf 7453232285785140805654) (lf 3539301) (lf 3539301))) (node (node (lf 87650737709102135901454371) (lf 8412634126500250615852) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1646789) (lf 9371972922318135263308) (lf 1646789) (lf 1646789)) (node (lf 2023635) (lf 6124994647185017716744) (lf 2023635) (lf 2023635)) (node (lf 94560953106443) (lf 7453340379872779288612) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 319495) (lf 1144019866924613643) (lf 8191246185913173721150) (lf 319495)) (node (lf 11068532857727317475340) (lf 15704342618) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178765) (lf 6051207673089068548108) (lf 3178765) (lf 3178765))) (node (node (lf 139273) (lf 7379535382582227583000) (lf 139273) (lf 139273)) (node (lf 105016045559979) (lf 1053967664244621366) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825364451407) (lf 1130514568150859812) (lf 69825364451407) (lf 69825364451407)) (node (lf 3408193) (lf 7231817312605183361044) (lf 3408193) (lf 3408193))) (node (node (lf 6107389979) (lf 954875276826345512) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 7822338331533634011208) (lf 1613893) (lf 1613893)) (node (lf 1925227) (lf 1103490773510832196) (lf 1925227) (lf 1925227)) (node (lf 3359091) (lf 6272631660065350516762) (lf 3359091) (lf 3359091))) (node (node (lf 10773096719422698307588) (lf 8634103141776224976940) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053954476615417994) (lf 1117021358502264922) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523817079) (lf 6272631650169745866760) (lf 8523817079) (lf 8523817079)) (node (lf 136347495235595) (lf 91265371078694) (lf 136347495235595) (lf 136347495235595))))) (node (node (node (node (lf 548875) (lf 14227767307) (lf 91266847801382) (lf 548875)) (node (lf 88859811120685952352403462) (lf 12482986042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990904631520952460) (lf 1103466580228128776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007707) (lf 7453250292487068925960) (lf 1007707) (lf 1007707))) (node (node (lf 221195) (lf 136348770959450) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 954865381221548086) (lf 7449468967) (lf 7449468967)) (node (lf 135254830104726) (lf 1130514567077117972) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178785) (lf 6272640659568023879692) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 8412616119798322495546) (lf 69823216705591) (lf 69823216705591)) (node (lf 7181475939) (lf 1130525563401519142) (lf 7181475939) (lf 7181475939)) (node (lf 3490125) (lf 7453250299084138692628) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 116559775957036) (lf 4228112411) (lf 4228112411)) (node (lf 8412670170696942895236) (lf 8412724213885960978504) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315497005) (lf 16845226072) (lf 7315497005) (lf 7315497005)) (node (lf 3506557) (lf 882806692369694746) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 15704612970) (lf 12348932144) (lf 1335443)) (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695949) (lf 1103492968507588616) (lf 1695949) (lf 1695949)) (node (lf 69826975227967) (lf 7453340364479616499720) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 918828891648401546) (lf 94568200896536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3691405331) (lf 1144019866924613686) (lf 3691405331) (lf 3691405331)) (node (lf 12691900407449987383320) (lf 134700241453078) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3162411) (lf 882806691430170636) (lf 3162411) (lf 3162411))) (node (node (lf 10256632915856673923078) (lf 12885426216) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1144019321196232862) (lf 9372062984415078187066) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13134604257418382180388) (lf 138001460478000) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277151) (lf 891794095985967124) (lf 3277151) (lf 3277151))) (node (node (lf 532497) (lf 7379562415175108132908) (lf 532497) (lf 532497)) (node (lf 48933166964805) (lf 8412670172889455689804) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007699) (lf 5682263782215928414216) (lf 1007699) (lf 1007699)) (node (lf 837753102634795032) (lf 828755800930730020) (lf 837753102634795032) (lf 837753102634795032)))) (node (node (node (lf 10000343173) (lf 136348770959414) (lf 107764488273988) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 136353133035596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933395) (lf 1130493675819008012) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 1695883) (lf 128653061865496) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 1026937269984591926) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 137999044952090) (lf 6510321741) (lf 6510321741)) (node (lf 3522871) (lf 6272568606372032331796) (lf 3522871) (lf 3522871))) (node (node (lf 84122774184073) (lf 1035930175722176552) (lf 84122774184073) (lf 84122774184073)) (node (lf 5570650179) (lf 9150539929242110165056) (lf 5570650179) (lf 5570650179)) (node (lf 15503777959) (lf 16443179096) (lf 15503777959) (lf 15503777959)) (node (lf 3457383) (lf 891795194289455126) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 8265096202707324796972) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 8412724220483030745172) (lf 1663051) (lf 1663051)) (node (lf 2056371) (lf 7231799291609604079624) (lf 2056371) (lf 2056371)) (node (lf 9060139048) (lf 882795694300626980) (lf 9060139048) (lf 9060139048)))) (node (node (node (lf 1368199) (lf 109960491647048) (lf 7453376426261984362564) (lf 1368199)) (node (lf 103915460059277) (lf 126458870415456) (lf 103915460059277) (lf 103915460059277)) (node (lf 117112149942421) (lf 134699570364428) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162383) (lf 675616915825278988) (lf 3162383) (lf 3162383))) (node (node (lf 1187981) (lf 7527172385566955733016) (lf 1187981) (lf 1187981)) (node (lf 105015911276699) (lf 1144042956669141046) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357382577569822) (lf 1130496976098770982) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178821) (lf 6125057704176870785044) (lf 3178821) (lf 3178821))) (node (node (lf 102265185853578) (lf 1117004865827602472) (lf 102265185853578) (lf 102265185853578)) (node (lf 55530236715013) (lf 8486421118188385828936) (lf 55530236715013) (lf 55530236715013)) (node (lf 61030076801067) (lf 134703328460868) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539315) (lf 7453223280784909303834) (lf 3539315) (lf 3539315))) (node (node (lf 125905692565637) (lf 12482723894) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 9371981942711529554020) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 7305649318299359805448) (lf 8523800631) (lf 8523800631)) (node (lf 11543863340) (lf 909828290939273254) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033171975) (lf 93464394334250) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 128655343566906) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 1103473177297993736) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 891787497708060680) (lf 2056379) (lf 2056379))) (node (node (lf 1269899) (lf 1035951068658057312) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 1035930175722176566) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 137998642298900) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359011) (lf 7453232280287582666764) (lf 3359011) (lf 3359011))) (node (node (lf 117108257235091) (lf 900814488306286632) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115691405487) (lf 8633995063081749282874) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789635) (lf 1130507971483648042) (lf 15369789635) (lf 15369789635)) (node (lf 3473749) (lf 909808493555744788) (lf 3473749) (lf 3473749))) (node (node (lf 6375858207) (lf 126455380754476) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 9371954905720602493000) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324303) (lf 5682227753418909384712) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 855768597501820954) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1089541) (lf 16644137080) (lf 909834881834975280) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 123158724870216) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679561) (lf 1130525561388253192) (lf 1679561) (lf 1679561)) (node (lf 14093884496544902398014) (lf 8191237149027105013768) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 253963) (lf 8264916047727113371672) (lf 253963) (lf 253963)) (node (lf 34638307680295) (lf 1008916274136809526) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1130493676758532122) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 7305766414088694906892) (lf 3326251) (lf 3326251))) (node (node (lf 711652314142883974) (lf 737320) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115691421881) (lf 8412616123096857378880) (lf 106115691421881) (lf 106115691421881)) (node (lf 1099004218327990436) (lf 138001997414448) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3440993) (lf 7305604289999667413014) (lf 3440993) (lf 3440993))) (node (node (lf 6510092313) (lf 7527172396562072010796) (lf 6510092313) (lf 6510092313)) (node (lf 1477229061188665412) (lf 9371900864724097204300) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 111830139851395718072385586) (lf 828743704423596040) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 83571944144920) (lf 101166076002340) (lf 83571944144920) (lf 83571944144920)))) (node (node (node (lf 11074117765) (lf 102263910252602) (lf 111063023157322) (lf 11074117765)) (node (lf 26941055131661) (lf 125358553464916) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 1433759) (lf 918817891968008216) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 125351037190198) (lf 1531963) (lf 1531963)) (node (lf 761933) (lf 134701180649508) (lf 761933) (lf 761933)) (node (lf 3473723) (lf 7453160227091591118868) (lf 3473723) (lf 3473723))) (node (node (lf 84122707067016) (lf 1026926274868150312) (lf 84122707067016) (lf 84122707067016)) (node (lf 14161584323) (lf 9150593972437638709312) (lf 14161584323) (lf 14161584323)) (node (lf 2040039) (lf 16845832302) (lf 2040039) (lf 2040039)) (node (lf 3391851) (lf 909828289865531414) (lf 3391851) (lf 3391851))) (node (node (lf 12013887651) (lf 1035922479141044268) (lf 12013887651) (lf 12013887651)) (node (lf 58829979607107) (lf 9150611997831264501844) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 675614718278418440) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 109960223064104) (lf 891802893555384356) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 40134926082057) (lf 1035937874786959432) (lf 999906875724726340) (lf 40134926082057)) (node (lf 103365704237196) (lf 126459138850916) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098995421161226388) (lf 1130488178797658132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293455) (lf 693631311650439180) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 8633977029991542095896) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 7822284280641524072506) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862863) (lf 101166210834470) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227975) (lf 7453223277486374420500) (lf 3227975) (lf 3227975))) (node (node (lf 221197) (lf 136347495645224) (lf 221197) (lf 221197)) (node (lf 117111747289283) (lf 954873078205808712) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261412394) (lf 138001863524420) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424633) (lf 7453232287984164061210) (lf 3424633) (lf 3424633))) (node (node (lf 125355399856260) (lf 14227767350) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285601153036) (lf 137999850315814) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114783975) (lf 747672308155727880) (lf 17114783975) (lf 17114783975)) (node (lf 442379) (lf 7453340380972290916390) (lf 442379) (lf 442379))))) (node (node (node (node (lf 1335429) (lf 15301640199) (lf 882798991359115306) (lf 1335429)) (node (lf 22542605918217) (lf 112163071557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695947) (lf 137997836484616) (lf 1695947) (lf 1695947)) (node (lf 2056413) (lf 855785093397463048) (lf 2056413) (lf 2056413))) (node (node (lf 5167751181) (lf 1117019160754192486) (lf 5167751181) (lf 5167751181)) (node (lf 35737416572945) (lf 900825483422728246) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972287513) (lf 1130496975025029142) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227943) (lf 7305676342096147333132) (lf 3227943) (lf 3227943))) (node (node (lf 116558434312338) (lf 1008900880973791272) (lf 116558434312338) (lf 116558434312338)) (node (lf 140200686117023) (lf 9371900854828492554298) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 1130514568553513002) (lf 15772442787) (lf 15772442787)) (node (lf 3342681) (lf 909828289731313684) (lf 3342681) (lf 3342681))) (node (node (lf 12819095703) (lf 900814488306368556) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 9371972920119112007752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503516619794991923246) (lf 630578717843881992) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3539327) (lf 891797394520850458) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630585349) (lf 109960223064118) (lf 999907975236206640) (lf 4630585349)) (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679505) (lf 1103463281961631756) (lf 1679505) (lf 1679505)) (node (lf 1148555360443547838) (lf 8191246156226359771144) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 81605370723245044590002182) (lf 105563317338136) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 1117002666804314166) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357895706) (lf 1130507970409906202) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211569) (lf 7453367388276404027404) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346069) (lf 15704342568) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953567416) (lf 7822338327135587500096) (lf 12953567416) (lf 12953567416)) (node (lf 61029808136231) (lf 138003608223792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 738672805482364950) (lf 3391845) (lf 3391845))) (node (node (lf 2885984291) (lf 8412616112101741101100) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 9150593979034708475980) (lf 13490512069) (lf 13490512069)) (node (lf 2007251) (lf 7453151213295266594824) (lf 2007251) (lf 2007251)) (node (lf 1116976279532273688) (lf 90165859450916) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 13221798021) (lf 1144016568994218042) (lf 7453367415764194721854) (lf 13221798021)) (node (lf 26941055082509) (lf 139652204838996) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 101164465954828) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 1026904284635512856) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957909034) (lf 1026943867054456886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123160135106764) (lf 1103486373316771876) (lf 123160135106764) (lf 123160135106764)) (node (lf 3244351) (lf 6125012668180596998164) (lf 3244351) (lf 3244351))) (node (node (lf 101165338624136) (lf 109957203165224) (lf 101165338624136) (lf 101165338624136)) (node (lf 15235342531) (lf 9371972915721065496640) (lf 15235342531) (lf 15235342531)) (node (lf 1876169) (lf 134702925807678) (lf 1876169) (lf 1876169)) (node (lf 3285391) (lf 7305793441184017317910) (lf 3285391) (lf 3285391))) (node (node (lf 24741763391523) (lf 8486511174787770613804) (lf 24741763391523) (lf 24741763391523)) (node (lf 99740291233317385788735498) (lf 9372062998708729348180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 7305604282303086018568) (lf 2040053) (lf 2040053)) (node (lf 126452897726504) (lf 101166210220070) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 79791760605869320014209030) (lf 1117004867103031372) (lf 8191264204709729747014) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (node (lf 14967005335) (lf 1130496974890811412) (lf 14967005335) (lf 14967005335)) (node (lf 3227927) (lf 7305604284502109274124) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 918817892907712536) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 8486367067296275890234) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621381278) (lf 1103489671985922086) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408201) (lf 828753600833699860) (lf 3408201) (lf 3408201))) (node (node (lf 761869) (lf 1144039658134208552) (lf 761869) (lf 761869)) (node (lf 125908377215173) (lf 8634031099575349706824) (lf 125908377215173) (lf 125908377215173)) (node (lf 137454725906602) (lf 1130525565549002822) (lf 137454725906602) (lf 137454725906602)) (node (lf 3539321) (lf 828755800259641370) (lf 3539321) (lf 3539321))) (node (node (lf 30239321546787) (lf 15435874358) (lf 30239321546787) (lf 30239321546787)) (node (lf 14832738507) (lf 138003608412254) (lf 14832738507) (lf 14832738507)) (node (lf 1693419988264583256) (lf 7305658325498614562824) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 12886007872) (lf 882796792335859750) (lf 12886007872) (lf 12886007872)))))) (node (node (node (node (node (lf 548869) (lf 13690830859) (lf 909818390100131878) (lf 548869)) (node (lf 88858040197222780681601030) (lf 109963645616186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14832738501) (lf 1130484879457419272) (lf 14832738501) (lf 14832738501)) (node (lf 2056315) (lf 828755799051681800) (lf 2056315) (lf 2056315))) (node (node (lf 900803498022609030) (lf 1144030862913814612) (lf 999910174259609674) (lf 900803498022609030)) (node (lf 4228243499) (lf 139654620758136) (lf 4228243499) (lf 4228243499)) (node (lf 16577519767) (lf 1103489670777962516) (lf 16577519767) (lf 16577519767)) (node (lf 3277083) (lf 7231862344203410636812) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 9150539907251877609496) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 7822320309438543102010) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101313244) (lf 1130514568285077542) (lf 15101313244) (lf 15101313244)) (node (lf 3342667) (lf 747678909386244116) (lf 3342667) (lf 3342667))) (node (node (lf 516127) (lf 105564659515436) (lf 516127) (lf 516127)) (node (lf 8412670172896167502018) (lf 1053952271081750600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315742765) (lf 1130525565817438282) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 909811792090628122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 15436144742) (lf 104465953177648) (lf 1204363)) (node (lf 1333091880732508168) (lf 126456722931776) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 14966972615) (lf 1103489669972656136) (lf 14966972615) (lf 14966972615)) (node (lf 137455329837244) (lf 101164197462024) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 774698310208405636) (lf 1053925882802274328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1035933474257109046) (lf 1466419) (lf 1466419)) (node (lf 66526426767385) (lf 1103490770423824406) (lf 66526426767385) (lf 66526426767385)) (node (lf 3424553) (lf 909804095509233676) (lf 3424553) (lf 3424553))) (node (node (lf 84022336846697872777953286) (lf 1144008871808172072) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287689374) (lf 9371972912422530613306) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 13134604257418382426148) (lf 16443179056) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490139) (lf 7453367392674450538516) (lf 3490139) (lf 3490139))) (node (node (lf 794655) (lf 7379535393577343860780) (lf 794655) (lf 794655)) (node (lf 15503843527) (lf 9372062992111659581512) (lf 15503843527) (lf 15503843527)) (node (lf 974931) (lf 630578720528236552) (lf 974931) (lf 974931)) (node (lf 10201653272) (lf 7305658340891777351716) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 4630683653) (lf 123154362794038) (lf 909831590682116158) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 125358016593996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 1103466580496564236) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 74774173384712) (lf 3219847) (lf 3219847))) (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (node (lf 11437512784544503480342) (lf 1026932871938015286) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869901) (lf 134700509888538) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 909804097925365772) (lf 3408183) (lf 3408183))) (node (node (lf 5972893717) (lf 126450682740776) (lf 5972893717) (lf 5972893717)) (node (lf 5033746499) (lf 8265096213702441074752) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 134703463465030) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 747680007421476886) (lf 3359079) (lf 3359079))) (node (node (lf 11208532131) (lf 8633995055385167888428) (lf 11208532131) (lf 11208532131)) (node (lf 13490495625) (lf 9371981929517390020684) (lf 13490495625) (lf 13490495625)) (node (lf 2023603) (lf 675614714117668872) (lf 2023603) (lf 2023603)) (node (lf 94567328481320) (lf 7305793448880598712356) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 581639) (lf 1144019867797536832) (lf 909831584239665214) (lf 581639)) (node (lf 11068532859376786243596) (lf 16643981402) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 102762974726248130400632900) (lf 1103490769752735756) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3195149) (lf 6272568601973985820684) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 8633913979596758794264) (lf 3288473609) (lf 3288473609)) (node (lf 105016045559963) (lf 1144039658134208566) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364451359) (lf 134701180977188) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440961) (lf 7305604288900155785236) (lf 3440961) (lf 3440961))) (node (node (lf 50031738740763) (lf 112156226453544) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 918844281186779208) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030211084363) (lf 1130512371275055172) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391859) (lf 738675004505620506) (lf 3391859) (lf 3391859))) (node (node (lf 88255274378863047984037892) (lf 9150611975841031946284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 1144042956669141082) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147495) (lf 738665108900970504) (lf 8121147495) (lf 8121147495)) (node (lf 136348770959400) (lf 855785095410728998) (lf 136348770959400) (lf 136348770959400))))) (node (node (node (node (lf 286739) (lf 14228217940) (lf 101166478655530) (lf 286739)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 1007675) (lf 765686709349597192) (lf 1007675) (lf 1007675))) (node (node (lf 352267) (lf 139646433181707) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 102260621656118) (lf 7449600047) (lf 7449600047)) (node (lf 135254024700054) (lf 134700107235348) (lf 135254024700054) (lf 135254024700054)) (node (lf 3211553) (lf 828753600296828940) (lf 3211553) (lf 3211553))) (node (node (lf 1677893651) (lf 9150638986443679940632) (lf 1677893651) (lf 1677893651)) (node (lf 96111964126363120197550110) (lf 8633977048683239768122) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 137999850258470) (lf 7181492323) (lf 7181492323)) (node (lf 3375445) (lf 765693306419363860) (lf 3375445) (lf 3375445))) (node (node (lf 6375596059) (lf 11543461932) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167501956) (lf 8486511190180933402696) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 69826438324327) (lf 138003608354910) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 909828290133966874) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 16643981319) (lf 891817184522125360) (lf 1597587)) (node (lf 58827831894059) (lf 112163608428616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695945) (lf 1130514566271811592) (lf 1695945) (lf 1695945)) (node (lf 69826438225983) (lf 855758701897170952) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 918828891447050372) (lf 7379472332187444281368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12550824099) (lf 918844280247222326) (lf 12550824099) (lf 12550824099)) (node (lf 52233044189211) (lf 137998776336406) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195179) (lf 891813890684928012) (lf 3195179) (lf 3195179))) (node (node (lf 10256632915856606773254) (lf 13422362664) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 134703328297008) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 909808494495481876) (lf 3318163) (lf 3318163))) (node (node (lf 794641) (lf 7527136367765052981292) (lf 794641) (lf 794641)) (node (lf 40136939708425) (lf 8486457149184428113996) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 6051198663690790535176) (lf 811091) (lf 811091)) (node (lf 900803497418096664) (lf 7305676355290286866468) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 11074084997) (lf 139647305891894) (lf 107764488454212) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 139651667968076) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107586627) (lf 747674511809495052) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (node (lf 136352328261784) (lf 1035944469373550646) (lf 136352328261784) (lf 136352328261784)) (node (lf 794717) (lf 1103473179177041956) (lf 794717) (lf 794717)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035))) (node (node (lf 101715094462613) (lf 1053944574500093992) (lf 101715094462613) (lf 101715094462613)) (node (lf 6644392003) (lf 9371900858127027437632) (lf 6644392003) (lf 6644392003)) (node (lf 1108012517094375590) (lf 16845832280) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506535) (lf 909809593067372566) (lf 3506535) (lf 3506535))) (node (node (lf 11476983971) (lf 8486457131592242069548) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 1859795) (lf 7305586267904576503816) (lf 1859795) (lf 1859795)) (node (lf 3624206347) (lf 7453376408669798318116) (lf 3624206347) (lf 3624206347)))) (node (node (node (lf 1630343) (lf 1008916276754251848) (lf 891820484265033796) (lf 1630343)) (node (lf 103915460010125) (lf 128657893703776) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330671253) (lf 1130525561656688652) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))) (node (node (lf 1187977) (lf 7822320290746845429784) (lf 1187977) (lf 1187977)) (node (lf 105015911211163) (lf 1144050653250650166) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321423) (lf 134701314867238) (lf 15101321423) (lf 15101321423)) (node (lf 3227973) (lf 6272631656766815633428) (lf 3227973) (lf 3227973))) (node (node (lf 102264984453258) (lf 1026937269984591912) (lf 102264984453258) (lf 102264984453258)) (node (lf 55531042086981) (lf 8633995070778330677320) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 138001863344196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 738675007189975066) (lf 3252619) (lf 3252619))) (node (node (lf 94569074278532) (lf 12885426230) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 9150639028225121796196) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798647) (lf 7453223270889304653832) (lf 7986798647) (lf 7986798647)) (node (lf 94567328858156) (lf 101166210547750) (lf 94567328858156) (lf 94567328858156))))) (node (node (node (node (lf 1106053) (lf 15033491552) (lf 909828291207708714) (lf 1106053)) (node (lf 126455515504774) (lf 136351925076026) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 1130494775062216712) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 909801896485978120) (lf 1007725) (lf 1007725))) (node (node (lf 1400971) (lf 1117015861950873696) (lf 1400971) (lf 1400971)) (node (lf 104465350082726) (lf 1053944574500094006) (lf 104465350082726) (lf 104465350082726)) (node (lf 66526963769429) (lf 1130488178931875862) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195173) (lf 747674509863337996) (lf 3195173) (lf 3195173))) (node (node (lf 117108257235077) (lf 918828887084204072) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115691405471) (lf 954865381624414266) (lf 106115691405471) (lf 106115691405471)) (node (lf 15369789603) (lf 1130511270018580522) (lf 15369789603) (lf 15369789603)) (node (lf 3490133) (lf 81369766428692) (lf 3490133) (lf 3490133))) (node (node (lf 10671579287) (lf 128654404042796) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 8486529204579442917448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 69826438291535) (lf 6051162634893771505672) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441023) (lf 7305793443383040573466) (lf 3441023) (lf 3441023)))) (node (node (node (lf 872488965) (lf 17046683659) (lf 107758045659184) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 125357748158536) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758963857) (lf 134699302109192) (lf 13758963857) (lf 13758963857)) (node (lf 14093884496544365527102) (lf 882780301137838088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 385055) (lf 9150359763266782461976) (lf 385055) (lf 385055)) (node (lf 34638307680279) (lf 1026930672914726966) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1130494776270176282) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 7453340366678639755276) (lf 3457325) (lf 3457325))) (node (node (lf 1253401) (lf 15033172008) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 8486403099391829803072) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892455) (lf 138002265882672) (lf 1892455) (lf 1892455)) (node (lf 3490145) (lf 7453178242589612261398) (lf 3490145) (lf 3490145))) (node (node (lf 10625756967207314849808) (lf 7822320301741961707564) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1477229061188665352) (lf 1117004865827717196) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2023669) (lf 7010429355525432049672) (lf 2023669) (lf 2023669)) (node (lf 1008889888475185176) (lf 882795691481890852) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 13221601413) (lf 1008908580441292858) (lf 111063023337546) (lf 13221601413)) (node (lf 59926672416811) (lf 126458065109076) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 76973666074636) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 7010429357724455305228) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 954846689523843096) (lf 1695903) (lf 1695903)) (node (lf 34638576115739) (lf 126450683035702) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101305045) (lf 137999715532836) (lf 15101305045) (lf 15101305045)) (node (lf 3506491) (lf 675621313871790100) (lf 3506491) (lf 3506491))) (node (node (lf 101165338640532) (lf 1116998268757737512) (lf 101165338640532) (lf 101165338640532)) (node (lf 15235326147) (lf 9371954901322555981888) (lf 15235326147) (lf 15235326147)) (node (lf 1892553) (lf 1130511271360757822) (lf 1892553) (lf 1892553)) (node (lf 3441003) (lf 101165136805910) (lf 3441003) (lf 3441003))) (node (node (lf 15235113123) (lf 1053936877918961708) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 9371972926716181774420) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991349) (lf 6051225685288554807304) (lf 991349) (lf 991349)) (node (lf 112159246352424) (lf 90167336173604) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 79790579942186610048679940) (lf 1117002668079775816) (lf 107759522218052) (lf 79790579942186610048679940)) (node (lf 846771849111306380) (lf 128658162139236) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002017000365523092) (lf 1103472078591655956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326223) (lf 828747003226963980) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 9150485864056349065240) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 864793389076840506) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202833862815) (lf 138001058676774) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260743) (lf 738671708655091732) (lf 3260743) (lf 3260743))) (node (node (lf 761883) (lf 139646433181736) (lf 761883) (lf 761883)) (node (lf 125908377182403) (lf 8265096218100487585864) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 1103492972668338246) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 747682206444732442) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 737334) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939107644646129676) (lf 16845283376) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2089207) (lf 828753600028393480) (lf 2089207) (lf 2089207)) (node (lf 1138742) (lf 855775194571587622) (lf 1138742) (lf 1138742))))) (node (node (node (node (lf 1597573) (lf 15301927012) (lf 7453376411968333201450) (lf 1597573)) (node (lf 26940786663433) (lf 116561118134336) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695943) (lf 134702523547656) (lf 1695943) (lf 1695943)) (node (lf 2056381) (lf 882806691161735176) (lf 2056381) (lf 2056381))) (node (node (lf 81000834017446539126980612) (lf 1117021359777448042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91880723694654925561987088) (lf 954868679756480566) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 137998776008726) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 954846693886673028) (lf 1026915279751708712) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 140200551866543) (lf 1035930175722438714) (lf 140200551866543) (lf 140200551866543)) (node (lf 8634112179769926238370) (lf 134701583630378) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359067) (lf 101165002588180) (lf 3359067) (lf 3359067))) (node (node (lf 14966579351) (lf 918828887084285996) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 8634112164368642523208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503584176538449985582) (lf 828739306377019400) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 83571943604235) (lf 909811793030365210) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409392645) (lf 109960491499574) (lf 108859033698352) (lf 1409392645)) (node (lf 102815948431523) (lf 139651399532616) (lf 102815948431523) (lf 102815948431523)) (node (lf 1843401) (lf 666609718919331852) (lf 1843401) (lf 1843401)) (node (lf 140204511576254) (lf 891787500392595464) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1187979) (lf 109961363914776) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 1144024264971190326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584816600607743361050) (lf 1130511268944838682) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244337) (lf 882782498684698636) (lf 3244337) (lf 3244337))) (node (node (lf 1677910025) (lf 16643981352) (lf 1677910025) (lf 1677910025)) (node (lf 12953551032) (lf 8265060184905422045248) (lf 12953551032) (lf 12953551032)) (node (lf 13208400242012121219142) (lf 16442572848) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 7231862349700968775702) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 8633977040986658373676) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 8486529206778466173004) (lf 1646791) (lf 1646791)) (node (lf 2007219) (lf 666607517547266056) (lf 2007219) (lf 2007219)) (node (lf 1143997877296545816) (lf 882806693040783396) (lf 1143997877296545816) (lf 1143997877296545816)))) (node (node (node (lf 1105927) (lf 1144016569262653498) (lf 882809986475393086) (lf 1105927)) (node (lf 59926672416805) (lf 15033172058) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972369429) (lf 134702523580428) (lf 48933972369429) (lf 48933972369429)) (node (lf 3260681) (lf 666609716570521612) (lf 3260681) (lf 3260681))) (node (node (lf 1140957193) (lf 1035911484024471576) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909018) (lf 1035951066443415606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 693635709696950292) (lf 3277119) (lf 3277119))) (node (node (lf 1269787) (lf 1026930672914726952) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 9371981922920320254016) (lf 14161633475) (lf 14161633475)) (node (lf 16711983305) (lf 138001460691006) (lf 16711983305) (lf 16711983305)) (node (lf 3309935) (lf 882787996242837526) (lf 3309935) (lf 3309935))) (node (node (lf 24741763391493) (lf 8634085127377715462188) (lf 24741763391493) (lf 24741763391493)) (node (lf 129206375243971) (lf 1117018059967332442) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007269) (lf 7453178234893030866952) (lf 2007269) (lf 2007269)) (node (lf 128651921014824) (lf 882796790993518630) (lf 128651921014824) (lf 128651921014824)))) (node (node (node (lf 684626317392527492) (lf 116557561413716) (lf 909835983762571334) (lf 684626317392527492)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 14161600663) (lf 137998641790996) (lf 14161600663) (lf 14161600663)) (node (lf 3277079) (lf 7453178237092054122508) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 9150503878454858579992) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8633941019886220738618) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 7231871355800711905300) (lf 3457353) (lf 3457353))) (node (node (lf 1279072873453092876) (lf 1117021358502264872) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111478853765) (lf 9150539933640156676168) (lf 117111478853765) (lf 117111478853765)) (node (lf 137454725709994) (lf 134703462858822) (lf 137454725709994) (lf 137454725709994)) (node (lf 3187075) (lf 7305676349792728727578) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 15704342582) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980237) (lf 16845283438) (lf 13758980237) (lf 13758980237)) (node (lf 206716307161204) (lf 7453232278088559411208) (lf 206716307161204) (lf 206716307161204)) (node (lf 12885426187) (lf 7453376409769309945894) (lf 12885426187) (lf 12885426187)))))))
set_option maxRecDepth 524288 in
private def p34218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x106c8a446418c2a184c8bf40858c3e1854309808522ea024c3208d55052a09c48bfc1cf049d45c61dd838a9aab1904675917522e2172c2e08d0f22fe087461c8d5500d2012c03f80830786460e0a8848ea2ff1904042861f0c2a18448bf818104e24606149832ca2ff35043208d0f22ea024c04282510c3e185430982710526093c0169159199a02348bf80e9226d45fe30a82930c2645d4049824f004645c4207913b01b606846c7513784fe019430a861122f919068ba9171010a094430a861104d601546928d41011e09f432080cf030206840ce81991b1e32cc666913b00c603a405e912f1a1e44dc8bed14922bf0cbc1925137843e30e403f813722bd190630a86110c820a541964641a2ea02146a091371872039c1358d251a1e06fc032917d22a2333402a9171012602a413e808f04a218543088325065e0a7c35d864308120ffc32086ad1aea3624118803d068a058c00a5137a2ea4544666805522e244da8bed151199a45d46a0805522e244bc687821f187244de6aa806900fe054c89b517b8c8619e409451798efe1a628bbc06900fd45d604291738c3e1854309827504f2025c149916ca2e3021430f86150c2602fc06280ed04ea45be13c916d8392093a8b5c77f0de545a605e868522cf1e04337515f81ee018c8af43298c3e18543088328a2cb4514346513fa27e05d40498c70810b35048a98d25010a094c675825518e201540499135014d458e07b9161817a457e338915d8c9619f4094515b80aa024c07580a6a2b30664892515780aa029a8a0c15300fd246e33f875d0d3d1fbe09380770cf208be3bf8658810b08bc30a8611010a0cb2117c91b0fdd02161178085052a343c6a0821b03e233aa3f7c7ef018606648a051538c2a184c0fcc09703f1453e1ff83e2a1a3026486851218c9e1a8248dc6130b9617040d0819d229d08be30985cb0b82246c890822f0342453e0cc8d8f199a12d46c490ed092508be30a8611045e0c928a1c0e90179244e3ca87558f0e1d52117c32f0c26248c30a89130f8e454c692822f0f821f1448d914f0c2235040749149081e44ec1e991431b1e362427e843b07c5448630a89130f8e246c0ce914b2241455635080bd0c9e19d28a5c6152295454e30a861303f30a4c12541f183e200740fc51518c2a05b604a816ca29f060430a8183030a3334659914d812a452a2dcc1bf040d02162dc8084a29704040b85149853e451e05e86bb228b1dfc33651438c2a44fc0b68ccca283333489fc17302ea3254638913d80a6029a89dc613082e104c5ffcd8121da36222dcc6150c22033c068832c810b021489a8bff0c22181c181913b052a343c6a085b9124a426449345b9843e30e42dc855d010544ee30a8611065a06840ce91398b961704246513782e6325289ac6150c2244ce06180c5065944be03682950abf071c10840858c2a18441928553010a005c00e85b9042a30e46878d55059236346a0814b043e228a042c55f0c2a184419291331aaa0b246c681ef1a82008c0e3912f010a343c10f8c38a2671854308832519d635541648d8d1a8244bc1108c39226301a4042512f8f86228c042814b187144b60368295038e084a194c0c5067e0ca22dcc5c90b72013c0288534a233179488c8632a257007c01881eea177014485d512981d6020a893c6330caf1e4432b87838f06186a892c615224702540b8512182ca333284cc5e521310c9e2e585c10752109c2464325864e0354192511f8bc20de4366c4db08e1195632a86cca23b1784302511b83a2074c2ea51198f22195c3b885fca22f179c2fe51158bca443a882d1050d9d444e86a8032a22317b431a46e38dc61b163c986c4a21f182431a510d8bae17a42ff47698ed216d2389c7770e25442e30885f10c75442639387390dad1c7e3c9871ea20f1c7c882c7930ee1194e32986c90585440e25d85b50e461ddc3b45101805a00bc28f50ff8526091a87ec291049143ee28190f98eea1ddc39a50f78bda0c2416050f5803600bc1c44ebf9d7e097481b41cb8396072487250f3839209a412350f186320bca877c48308f6042a248c359092143b604c842306b20f9a875c119005a07d2874c2a10d32439e3bf86ba85ef185417e82f6a1cb185417b50e38c22438617f8626a1bf01bc2fc83a8a1bb1d7433f454b8752151c2a585d4a1b703340698032a1b3176429690d78c361cfc3bb8788a1ab072c0e685d4a1a702643098c3521a310941f350cf8b86173c246472b8efe1caa866c06921970f2c04150c98bba17c430250c78c22184c30a8b2aa17301a485c44918132108c1f0448b8922171424550c58a0a189a861cc2f096a30d2860c48d091617e485f50b181320d4c85850bf883e42f603783bb06a20ea285dc06901de42e61e38082a16f108427e50b580d2107c1e083a8a16701a407783c7010142c61fd841d07c142be30d83330f0a1e1c37250ad88fa055a855c4c70c1a0f442c290a98972186c38f90a78f261e0a852c1cf048d15d6306858507a215d2851c5d70bfe149c850c7730e7b1e1c39e46b78c361adc3b1878aa13f1364313509d8c1a131c1e884bea137130c25d50998bfe18cc84bc771212b1e4c3c85093821205aa848c5d70942180a300c5d70bd21802847c45508ae00ca846c60f05520c1416e4219839e0a4410c508b8406088a2fec5d70bf9) (ReplayFast.packedGroup 6 0x46dc093867f0eba19cc05e84150832481a639c04f0c86054c07487c1225204dc042822f04fe019430a81bf22b607bc014802d02de457c3ae867f240231cc0bd8c44a403049c07b80f318e9457e03286730d3e02f42cb820c8f8b44a4042827f00ca184c49187c50b2a03a48a347c1a252021413f86110c2a0c94197915f0f8a03a43e0515f8c2a1844192832f226a454c10d821f03fa03a48af8c19124e334a8f9c23323d702f48b386aea2bf023c13f806523420a8c2ca86bb046644de3bf86aca25318444cd4c91992247ac62a46438f4a190a455c0eb00fd1e9603480ef0796021a323c419082a103c03491ef23a631ac1e0804b2251190e042864b045e190c323864f882a10648f44647810a192c117864301d2019414187a51832023c05e91ff0cde19d4323864f0d5e1c0c3af88ab22b209546018093226d456603280850506023c30a861122be468289bcc93011e0a0c02a914f185e15bc2ce85370a7a30ac03780ed083e0efc05583a907d20d041ec48ab837e023c141825122e608cc2b7914f185d1e9630a8613012e0a4c125824f04a245cc135802d1926456489b808d181d190e07486150c26087c32180970526092c1279173004600b401891591156480404687a5027e325a455c613081e105420d83e71b0e03b40d080da8c87087c07480650c2618449029203081e105420c920723e6190c32c9209195604fc4558595114d482630990ed23de32a401b813f00ed481e3098d1d21da3462902c08f0f4a04fc64e5203843e03a48ffc065050602f433686430d7647fa900c09705261854309824b04a244da8ffc6150c220c9419782a4a3fb1dbc34e4c938436087c6094c9184ba09546694c7d81de01fa117c6150c2206741929135065a0cbc06580d9052603a48a5919d00d608bc65c8c91026a03e40b98c7c9923452c65c813702a2053c60c8c7d192246fc3488c8d8ede1972117d14b191a324c09b8151029e303c8f98c75045e46fa649d14b00d6184c09a801b005e03e403f83e718ea303c661821f028a15bc4534c8d80d618543098c93026a006c01780f900fe0f9c0b98c07191a087c2b7894f02ca25ca649c13702a2053c8f986430d1a324630881b702e613fc64884fd0a02324a8f9c0650506184c308866d0d3202f420a841923d2087c8e285910b2e26028f4c613185e43b461551bf80ca087c8f4464b8c82192c035819d229632dc8f98135029e46fa8f9d14b196e03e48dfc17318f5192e3208089811203a464d81850c95022630a8613011202340478cb719da06648df464b8c82326c031808523f20a0c05e86710c9619f48f981411a1547ce8f991fb80c604a28fcc613082a10648fbcd0721da340a8d2c063234947ce07880f723e51b3e3c986cea3eb039c071914f180547ce8ac8cb6a3e3035c19651ef8c26026487683e307fe31a28f6c6af12a20a828f5c253189947a601c8076a3cf341c29e8d78a36746cc04f46678f02199a8a3d1470541429e3098cb7198614f48768cc08caf16d430d90a70ec918d632b8634a3cb175c32b9114a3c731a42418c6ea2fb024407480650906348c30a8611031e45f40ce84831a4612d40c7809100ca09448f080bd01ba039c0718c19232231528f0c2510122019430a86110cde19c4323864b0e061a741048013226a0cb41eb80cb07d202740568c54a3bf023c03281bf238a4776119869b23b71e0435751a9a3521a728ecc0652389475e6838c2f238a039c87451d58cda1dfc3325191812646428a7c41d229d474e20a84191af1194637d80bd0ca219da8cfc6990d42190c32786590df2467a8e8c6710179473e05e866d0ce2190c32586590dea467e8cf807aa39b1dbc37a51cb8d421cbc37c51c980ca019c68151c78372093a8e2c1bf0411470e69a91c18a7a47028a7c0930c26453a8e0c347073d46fe8928293005a093a8dec613082a10648ddcd3721da34d28a5c095229546e68768d7ca36f03c407b9159197146d603b8003024d249e02790cc8f83184c3088923124e1f042ca9148a367199c4a8c7810d791906042864112a145d6026807e9a97026420e80da92a345cc8a9829500da18543098611064a44d41968211065e032406b81810342066400e80310372071c1f389511a9632ec8a1c17518b5352e031919d2366352c8a1825304aa31326a5c28300c633946618d8722ea03a420d8d4b22c604e464651b398aa46c60ba8cb892a30674064915312a23272320c29500da157c32051af8c3e1854308833f064946ae8d580bca35b1dbc33e51ab8cfa46a63b78670a34f437409351a5817a19c48d1c64b0cfa04ba8d0c0bd0cea0a8c361c64f0d85467e0038398a33b02340478cb8a337071c02a81eea333163c4ca51979972062c64e5195812644f28c9c77f0cf1464602580a6a31f024c0b980a700a631e28b1c06322c5463609b807ea317018c01d80e5027e462603b9145817a451432c46418c82461e14a918580da0842320c61f052a024c3208271003a461406180a68d0f1d743434d4b8442094c8a18d4b228230ba8a1c289011e10542b782330d5e191c3379142a30b0a5430a86110659254601691590062184c06b81a1033a0f9c64f8c99192e32ac65882530ade12d44eb494d8c2a184411689510b1e25328bfc6130c22248c493858f124145d6144808f1a6e33946c3825301d2)) (q (ReplayFast.packedGroup 6 0x18541978c49064a31cc642c2b9190945ee030917a990b32141088cbd01ee04fc072818100c248dc8bdc07922f6196291bc0c3019200d401b803d18c248646ab4aed81aa03243098615037206fc5764c85990a355c919c3b31abd32161088cbd018603240b98175190a31840299219881202a2639c32f0c2a1844624832519f60c141848211196e030c06486110c2a05cc0ba81b118f6314c59280530152342c204843319fe0ecc5894c49827e0394108818100c246a465b808d243a19e433f877f0eba19643398c49017a31cc668803b00ee08846784c7381ca030c0648061243201dc01a803718a6029c678826b18e5486614c8cf09893312468681a119f60cc46785203827e039410f827f0fdd46a609f80e5030201848d4808d243a19e433f877f0eba19643399203043e08740c080d519ae0a14906c0bd237b46f46a05203827e03940c080d500c21fbc03b827f050a00ec66b51a9827e0394108818123521fbc13f8cbaa35308449014839850e09f46964211a352066c41c8d0d22ea348c0af913d01ae035406780c90c26084401883e71b1e15bc6c351a99072035406486130c2a46a4906921919d9483641c8c49033233ec072815f227a0604030808f050e02f4338876f0dea4834917cd070ade343a906c8391892035c06480610c2643b41f38d0306820d4c1cb83af19fd31263098c48a38f0a3c69251b781ce46d619882a4a353066c86980d5019e17042e591b7042d336e06a80cf0abd2b6e1d7839890a3035406486130c2a16e410391c7193920e6869819915b6328c14580e510a2018430f833b193e087c198883924652b6e072885102be44f40cd818101aa018456d821f043a335c917875d19b52b6e428818115b60a2c09f87ef80c246a439786a1040e003c00287eea353018433086812369430e20d913a841746a41054adb90a206640c080612186039409f920d00ed2a3e308861515b60c1c5474cdb8cfe0604030813f025921460cc88510572336c10f8d2ca2cb02f48b281b690a3066486980610c3e184430a8ca301ca0a2c19d9231043e0cc49198851061a2192919d0d30332328c198819b196248cc0c09235817a19b43bf86bb054948ce3098413082e32ac8768ca899b7066403082b92186039409f80770cb21dfc33c8cdaa43348641274cdb833204fc0c0806119b63214079812899b7032466d52319a5a0ae464f522f850a06fc04786730d3e02f410685912276363a916caa915fd459e00a80bd22ce1912359c72f0d65335e309861519ae34448b6c09722d948ae1f38d368ddf1dbc3775229839209d2913c0f90c851bee37086faa3ab475405e52258cde02f2911cd1105b234b28bac097240932be8ba8caea44305d4629521f991a19a290ec0f7024d486e16c8230a43300b40b75217811e08c2354c6a922b548568eb8778a2b7175c8ad46a98d521de2909c3070665484630f8278a40b184c30a92048d531d8c3548222a41f1e54368c7870da1483632c877f0cf204b2335c72f0cd5482e4938cb4a41309441515205839e0a441275203843e32ea900c3af197d47de2ff91dd8c361dcc3c38784a3af1d8c35451b78a9a124a8d3c5c122ff172c24451758282052c6054caf995e04fc619515d8b96123289ec61313fe457489e86110c260c34542515f8186033c8ba515d8c26185450a513d8c2a44f43098a14a27b184c89e89fea2b717942ff51598466452e8ae86b08c97192c67847218f0e1c8289ed13d22b2181c8a586c6a2b30aa42f68607058604948ac911122961e528acc5c10b9644a28a5c7870da2324a89ec6130c222a12894c4df0919439e8d686b08eeb1ddc3ba50c78cea02f2388c7870e212bb61278d1495530cbc3098615155244a486346ad8d5a439c14f49eb8c26185457649b18c22184c30a89ab13d60c1c4d84b61837e47742dc4aed95fe2aa6308861315520c141868b60955318443098aed060e2aa2894c309152d44966ad84151ac5434e0cb914a99b7185466d50c3812a185401c8c8519b703ec0b74c9385520c3416f47918f261e4488a40b5816a2442194ccb90ade330a05ac641016a33dc10d821f19b6308449380c3065131d68618c0e82cf059c2738cca98e709f413f8cec816b02d43254c49882e104c8fb47c58186032489e47c18f8231040b98c488f8305ec0ba8c748c8701ac0ce8134816b190c05a8c7303024494017809522961f0404291530c261f142b78c93083a0f9a649c185195531ce034818118e6006c63c8151026931ce0348c7902a244d403f47c18c26265a05ac643016a060413f806522a6184430986150f82275c49189ab13d6087c649816709ce306460781bf224a08cc016801b005e03c407d86b103e6434c603876f0a6630bc3248c29068a011c00a47c18c860604042827f03f601948a985c90b82184c3e2856f18e631e4892802d003607bc64987c098f306140c18c9698e702148a986430f8a15bc0c0914b030607ec2e485c10c26303c661821f21da153c8bf47c58302060c0c28cb9229632723e0d17f0a6e193e2a790ed23ad190e3e2821f010a454c07486431832193c8ac46438f8a086c07487c10c8644a409b8085045e09fc032915302a631cc6698c9918f2023c0df80f3234e457a639d15318e6023c045915b18a931ce07487c10c8604dc042822f04fe01948a98c73193a) (ReplayFast.packedGroup 6 0x473e69b8d1d0606187c30a80ed0676471e6358275237309544d251b18c3e184c30a80970496093c06d81c922a946a60088396a337094c05a518f887a036a8aac0ed04f144fe3388c8d00f544ee8a78c6ea273453c6384d319a46315425a914f1a39022607280889a2f32cc6b180f705b205a2428c8511361337e6518cab19b708444d946778cee02f21a7c4c905b2181c30886130c2a15bc25a84b704222cac11a823707b22ff4316834e99a732c425a8caa98ff32cc20a8caa98d31ac43b7867d15b5319690384151a492ffe3098bfe989b18bc2764bf987d20f8a56dc061027e04a2194d13d065233324d9c56f07b9219606180c924311f1614391c687ab05d4637434f838607042c6865684230a1c16c8011002605a41ea8236811308441a78cbb011245d430f817302ea31fc62d8cdb04e21f122afc061239d0af61a0835324020e5a15bc2bd056e195a1a7c08922ea0354067861f069e190419d86dd10ca157c13849b1a3a636042088d8890cb08440449175233a06040308865027e052c4d98d2113622fe41298ada97f309544d849b39ac2067c6514865842202248ba919d030201845fc8865189a09544d88175197926c63088615066226944d891a1136616546664c4d842202248ba91b097f3018401d822100ee19743b786bf054246d41298d1490cb08440618865196a463c626486581120354067886495db19b405e4adb81122b6c0cf8cdb19d12b6e09f8c45233632624d2c33105b226921a7d0c3069d21460ba91ee869f08440449175233a060406a80cf00c2190436e80bd0ce61d7436f834f0442214419891a104a221946758cb519a618bc16c831090cb071c109855103e1214666d8cde869f45d42af834e8dbb20e41408d14869f02f48a3866d0efe1aec8da8d1504a6337a044c34f033a0224187c30f051a0a3c67d430f9a1e0a2c6b1408981ca0d3c0ce80890422060406a80c900c2184c30a830f1a1e33346b18d8f2276023405e866d0efe196436e8d25049e07246758c7b0296363236ec211199a02340c08061227602f433787810d5e030c16c81bf0462094489f430f81ca0d3c0ce80890422184c1878d0d1ac2332c36e8d2305b2214420a84192372361a428c6dd1a4606fc1088ccb011a060406b80c900c2184c05e866f0ce21e043b786af0dea08dc2b78d8721da0f9c6be834106a614f456d8d708dbb0844665808d0302035c06a80cf019201843098615049e00c40dc81c907ce33a46c3821d007610541a680bd0a6e14f43368d7d0efe1d9a187c0e5069e06740c080610c3e184420d833b061e214404680bd0ce21dbc37a86dd10ca33ec6838cf10c5e2bb25f3c33116a1219606a8865043e087466b4aed866212d45a8486588360604030808d017a19b43bf86bb0c3e067419d886501aa032430986151a2a34b41258aa184a20a82432c62f15420cc4432867e9543023420d861116a22a84432c4b51a6d214630f834f033a0cec20d82110302184465b8cbd197618bc10f833110ca2a82187c34f033a106c1088181011e0c3c65b8cbd1976087c1988aa08ecf19643b346dd81ae035406480610c2618541e683e700620d041a9824f1a2e33b436e9206861f106c072818100c2023405e86730eba1b7c338876f0dea19bc3c087030d5e0d3c0ce80d70192184c18790ed07ce0d041a9914f244221440ba8c6890a3018429e8399075e05d463246dd8a7a2b6a187c08d0836060430386110c26185436e8cfb15da2fe46ad84b50ade2c841198be707b60f7416d862b061d1b7630386110c26185431782d916460c4c59584b5096612bc2b685691a0e2fec15dc2bb056a195a34cc56f16410d3e0449138869b4554104430f8b1a0d341a781770cad0226044819f19360c3c10f8c9e861f02240cf81a119460c3c1988c9e861f02240cf8c9b0d320684651828b00c20c3c1048c9f0422325c0468ca30302187c19d89eb19661644550469981aa03243098615037206fc1278c9c861f0184044819f0342328c1088c9719360394187828b0d321dfc35d82a524610c3e145818101aa0324309861510a21a6434e877f0ede1aec36e830f05b232741258251053e327a639c251049531262b78d1495430a3403080e724691d9e1d483ab00f51a863c387670b6919ae33586a0951f087c69e467f8c221854547830506122c8a0ffc6110c2a2a845a8830d15ed02266398c4903fe04940448cf083ff068409f80e50422060406b80c900c2184c8d4867f0d221a4c3b7875d0c92197433e86731a6201dc10f81ff03fa32ec69e808d01ee02f400a8413068248aa698c13f0302018400181288cff46a409f80e500c248e433c867f0efe1d7432c86bb0ce6483403b8035006e00f4698827f054934c606180c918b64864698520d81ca08440c08061043e07fc65d808d241948e60c080e5027e06dc0d0821100c248e46658501199148e60c080f70251321612887c498f7018410e803b00ed31ce6398c85235131ce6428211189204fc072818100c232dc67d921d18e619f462981730ede31ec36e87c5247233b4143923b85b20c3a642c211189204fc0728c85196e33ec6398c5302e631ec3e29239042232dc67d8ced050e0944046818100c233c468791f9234148e6128806104d633c46688281044200ec14f8077246f323435f4c73842205d465b4c498c22))) (q (q (ReplayFast.packedGroup 6 0x6dc1988d36864f059c19381c30c22022420784fd05b2184c30a83cf07a610e458a498186622bfa108c3911361070e1938287031a059c0468061017a19bc33887810ede1a1435787030cfa08444c081c31af2120c65580f70252050c6c2498184220c9c143808d031a018405e86710ede19f40b380610f8a03dc09481431b191f166c0848319650ad60c6808d056908461938287011a063403080bd0ce21dbc37a866f0f021c0c357868505b2059c26f86070f8a070c5fd834904220e5a1a4c3b11b090846357808d00260d2411b84c90ad242a20e1c2d9050e063404686070c22184c30a84b7096208442b783d9046e216411a8b2b07d216340de81c303820944316809d0cae2fc45f98055015d1f166c48327050e02340c68061017a19c43b786f50cde1e04357868504222602193c18d02ce02343098615064e0f3404c90ed084a0f8c1f383e900620d4c3e28a97240a09341288c5517fe340c69a8d67043e00f48f791b319c9315630990ed083235d489c856d007a487c04f4a97a29e2a3e0ba8c548f8b109404c861307ce0d4c1a0802521da0c0c03087c5240a0c3c05e866d0ce21dfc3b786590dea15b45478ce31a052a3e0308397073e0ebc29e8cfe8f8b109404c861307ce0d041e68061240e2a5c37a876f0ce21f1405e4327831a059c5478327083226c420a8c650906025c9028c7f23f20ae49018d36864f2a3c147818d02ce023403080bd0ce21dbc37a867d064e45d468e8c991a32120c64e80f70252050c6904c99a2ea0d1c54bc061072e0ec46904327951e059c15d8a9702ce0634147808d00c202f4338876f0cfa0c9c550c0611a06120c64d80f70252050c6854327812e0a3c03080bd0ce21dbc33e866d0efe1aec18186130c2a33440688ce30906358410f832710bb2a8412643278ce21dbc34e866d0efe196403080310372072410482070a6e0ae41938c99075621726b0c061246234ec64f81430259338e04b86710ede1a74336877f0d761964147808900c2184c30a8d35043e3394128824d005a06e40e4820719c60ae463d8ca919d304dc09a4ce5851e0a82668c0970112184c30a824b04a2334421391b099a319b43bf86bb051e34d410f82a0952f0a3c046818d00c202f4338876f0d3a1bd41c88a971a0e479c69b821f0412004c1cf4a97811a018405e86710ede1bd41a38539152e0e5a5fec0970cda1dfc32c80610c26185412781c919a200ec110807b152f0ec46854539868e018405e86710ede1bd429c42bb851e02340c68061017a19c43b786f51a3a33b454b8d1909060aea54bc06123812a3e0b386130c2a34946c48097240a343c54789b107a6120c65982b902ca2a5a547cd25012e48146878303061e06340468061017a19c43b786f5151e360424182b519652a3e1a3898193020ec46c6498180c20e5a4a7c2b90fdd0d3e140828b19e10aee64e82b581ee0ae48d241678c260aec0b390ed1afa0ad44c0834f1ac2060c6c7894f051210640468061037e14f4547834c869f2604046818d069d260606f913a869f363c144861321da35f420c809900c202f4336877f0cca34f48a7841d17f231ba15ac2bb1b1e184c0b390ed1afa106404c808d1a464814686828d0a7a0ad41a78d61031a260215ac2bb0569260604c92051a1a260430990ed1afa2a3c2af49818c2643b46be83af216235c20b3c2bb02ce0ad60738d3c82cf0aec6c78d87082a0ad46b0834f1a4615bc0b3894f8c8234320b3c2bb1b1e02340af86110c26185469e821f130247fc0b3894e869f0224308861523010ad615d8d8f082a0234030818d051e02f433787810d0a1abc38182b522ea0d3c69142b58576363c20a808d031a018414780bd0cde1e043578d0d056a348c2b782d9037e08da15ac2bb1a1a363c20a808d031a018425884b71a7a087c15a453b8ede1bd48e045398a7a0e7a15ac097051e02f4338876f0d3a2ff430386130c2a451c128824d037207241a6820719d214ec29c82b504be195a5fcc25517f212ca42ec03b00f51d9e3258cf68ceb02146b142bb8b82184c15d90ed22fd15b60308d0f1b0235046ba821f007a0ebc03d44b3806e027a15dc4b52186063c0468d89057612cc6ad829519ca15b2259c4b50966347415d827b1b12430c0c7808d00c20b643178d3701ce02f4339875d0dbe0cc418844b3a18602340c782bb04f6018425a8d3701ce02f4336877f0cb2032c9028d07043e36241498d5b0c5e12bc29b91e7217e35ac01e807b07663612257c0bd0cea1cbc3af85a0857712d46c484af0966430c0c7808d011201843b38d1d0512469c42e8d5b19ca02f433786730f021d7435786df0c820aea42ecd1d0c22185416c862f10be21748e780daa34f107c8d34767896a3624861818f011a3394900876699cb039c69b456d9a0e34dc189c21f23fd0aee04486110c2a0aec1968d5a8577341c0df828917f6063c046860705b218bc11882370626161c2b682ba8ecf01843098615012e48141278d07004600c40dc81c9051a339405e821d007619b41a6877f0a6e1d9c8f3520181a6033425a8d892186063c046808900c218443098615240a093c683802d037207241468ce5017a087401d866d0ce21dfc3b786590d3a01dc1038137026a0cb466982b91ab5474e64686b0a27f44fc05e4c6b82ea31aa8d8c6130c2a025c12780232361) (ReplayFast.packedGroup 6 0x2ec194422f8ade32720b3d16b0cb103d60c881951962434c66540bb81ca059c04480f5081e02ec11780850c8246f420c91f9152e319410f82ba845f03d40b3861f0c2a08bc8de832705b20cec1e7c33115ed0c9e07a8613224a19d48768419079d07fe33f81fe845f03d40b3861f0c2646f41178419082a0f3c19d90ed1ab608c619881fe845f187c33a8d25012e4814687833b043e0cc44a940f582ce08bc07a80850c820c9c11887670577018403885c90b8218443098615129625dc4b9858f045a15bc3278970846303d43208327010a08bc0b3808d02be022403085c90b8218443098231152e33b410f897712e6163c4b8854f0722481c8be9197017a47848a342318112184407a861501b20cb207ac22f02ce0234030861303060aec8ba86dd017a19bc3c086850d5e1c0c1eb864b01ea19d46ac90ed1ab60f8c2b789b307b6004c1f4823304a2095463080ed015903d642886dd03060234309861505b22c8442a8169001e03d407b823104a2095412991ef0ada337c5f8856f0d32120c6bc464b87ae060c0468061045e0aec8ba86dd017a19bc3c087030cda1dfc33281670c26214c33a864b1ab602648a7841d17f23182429c3d703060234030822f057645d436e80bd0ce21dbc37a866f0f021abc34281670c22184c30a82d916422c8c42a81690022003c07a823104a20954129856d0b1e0e7a2b6cc9518e233ac02c8bfa87af0aec8ba8d1502ce0d2630f867f067607fa15dc183045e059c04680610c260c3c05e866d0cde19c43bf87810ede196435d86850d5e1c0c34e834905760f5c6ac8cfb0cea43b410f8d5b238a26cc29b8345217e355a1ebc167045621441878183011a184c30a82d9164205a4007823104aa47bc9178183011a059c16c8169000603c430a88530c222c8c0448061043e471403b8b1f026e04d468b42bb8692060c0468061061e02f4336877f0cb208bc15d8d5919f6345410f83d7217e355c01e923300f50f5e04b86130c2a14dc5f042bb8692060c0468061061e02f4339875d0e5a19c43b7867d02ce0aec6878aa117c50aee1a48183011a018418780bd0cda1dfc35d822f02ce184410f82bb012e15b429b83d712ee2c7e30986150b1e2c8418382a487af08bc10f808d00c202f4336877f0cb22ffc6c083d7217e01ec6ba83b31b190aee1a4822f02ce187c3088d25240e0f3415d86990c5e0cec5f3456d812e02f4336877f0d76184c30a834d037219fc1268251053d0d260c1808d00c20c3c05e86710ede1a7433787810d5e1a14336877f0cb208bc1c883490ada0b6467d8675043e14f48e2456d8b8217242a78167011a1844309861516422c8c42a8169163e003c07a858f046232542b6825104aa016c6388bfb81da029a1a4c30f030608bc04680610c2618541a48cfb1a2a19d410f80970a7a2f861a689d58372093412891468693060c0468061061e02f4338876f0dea08bc4ea8d0f19da2f841a44be3989a34325f0c0d917f927560b38183011a018418780bd0cda1dfc35d822f043e19fc152422f82ce0224309822f1a82275469a8bf3083e2a5c688856f14c92a5e14991b093ab19046788d410c3e17242e086130c2a0e4429e854f17c22c7c4b8821d152e08ac2b7822d1a6e27548a78274952f34441498cd6845f059c04680611a5a06346a0828f017a19bc33886730f021dbc3ae86850d5e1c0c33e872d045e34d45f98a9722ea336c6884a979a5a35040c6816719e22f8c6268d3c845f34b40c6808d00c2350414780bd0ce21dbc37a8167152e45d4688822f076234ea54bcd41152e10841a44bf38c2646ea3b3c21f0ecd0f5e0468061017a19bc3c0870302ce00d4003803707ae2fcc63883e904a202ba5f9c08d00c2059c10f867f22912f8e2418d60952f0e442e085c90a9e18446968cf11a8234f4317853d17c508be0468061107202f4338876f0dea19bc3c086850456059c911822e864f0c3c1938d548de701ec32c877f0de60e5a428c42110a22a5c5f98bf10d312fce20f8d5897e3184430a82d90c5e2c8a54bc41f1b01214620f8d188d33184c30a8d7d1a46363c87682d90d32361a325c3471365082e10580bc87c7184c04b8c4911150f3e2078850862702641f1422fa35205a20e1c061017a19b43bf865900f600141a6416781ca059c320816722ea2a5c0e186131ab234b487686dd224a2fc20b3ca9702ce184404483cf09fa13fc0af80710c2618545fd8bf3064e08bc876848318f246bc657864b062631fc07b8adb0cf20c943bf832f0d1a06da189c08d00c202f4338876f0cfa0c4c64f80f715b508be2e085cb1a0634d42478183045e35225f9ca970386184c6ac8bf321da44925fdc1c30ce92fce1878bf1952e059c0e1808d00c235642418ca31abe03dc0c5814322c12a5e0e1808d00c22a5c33a8641083234b46af82830762060c0a580bd0cda19c43bf876f0cb21bd403c8007072d2a5e1e781c3011a018433a841906920c9c37a876f0ce2060c05e434988320e440308a9706820d1c59591e706920e72595c613162b02641f34a97883201841cb839f076214f468543cf8842059a193c283051a33c20e1c0e50386059c2128611011213f43098099084a10e41f1421187620ebc6b741c3831a059c04480610c22070c20784fd09fe08441938d79090632ac6c280f7028604a433c877f0d1a)) (q (ReplayFast.packedGroup 6 0x432a193c1c703e90ad68ba80850e063072118c0bd0ce61d7439684e8845f47ac11b4089811232dc0328cc3012232f41a78cbb030e03a46668415017a19b43bf86bb236a021460780ef0436482a108c051216502260448d5b011a060c8928d2d01d233ec032827f017a19bc3c086af0cea0214612806901de0f2c10880831a2a0064117421184fe021461281bf0ade08cc1288255042108be07780690c3e184c30a83cb124e020c00e804b04f209320ffc06903fd08468c88c6083ff013c0414089869e0634046861f0c22184c30a833b0112032406a81ff1a0e34dc6c48065066203a43168d87033e32ac4f582b915122ab416c85951a3a31cc8d041ff8112030c06a80c90c3e0cec30986150462067c117824b049e0f3c135825103fe12c425b834f031a023430382b5066203a44f583d3064e15ac2b383d517ea326c15b821087ab01948d043279a1e33ac032821b22910ad6308861519e22fdc6a0923104222aa415a8a9b0b1e1bcc19342b582ca07fa108c1ff096212dc30386110c2a08444f5422f8c3e0cec1a7867f03fe0634046833101d227ac1e9822f00c602f4339875d0dbe0f542b782b519d90f560c68d0f1a4a0ae491d42318c3e0cec11886848113187c19d834f031a02340428611011230bc6838d371b12019419880e907aa025c3168d8718d6026c21084fd0a761a4c3ae86730c8e02f2316cd890c2218543178b5102ca2c0a1eacd370662021461780690c3e0cec14b8d1d0a720b6404980eb02e218b2044c0890dba08c432583d4842315ac2b38a8904222ab2325c097069e063404680850c220cc4074864b1a1e305c8fc842109fa14ec349875d0ce602f403191c90906326a325c0e90662025c0c6808d0c2201943258415017a19b43bf868d0c9e108429d84fc8c9f063404680e900ca105405e86710ede1bd404282b51816120c8e08c2a8c9701940748331012e063404680850c2230e421084fd0a761a44349876f0eba19f433980bd08221f1407b864e8a7713fc075804b00d206dc09b80a9086602021eac4df069e03a4910818d011a01940ba8c71082a0ad405e8c450ce214ec8f142318c3e0cec1ea87670462192c686423181d6012c30f833b0462063404680e900ca0d3c20a80bd0ce21dbc37a861f0676192c03482bb082a01948e08d7c8463363c25a82308ecf02143088c3918ea30d4198862f16a10f5630f833b0c960f5236ec61f06760d3c0428c1d19e246f46a080690c9634f436e804b01d60aec2e085cb091e021460e804b00d215b469446dd80ca06340468c5b01c202f4338876f0dea0ad464f848323850f3e04b861f0c2618548b7824a8113187c19d82970cfe02243818069079e024c0758170879f187c19d867f0c2a09d454786dd0c3e0cec1a783ce8e0702143098615187230642b782d9130119fe30986150cfe488c91646f380460074042869918391b768dc8c528693012c34c40898112343425a83488d33155c041462d8c2a2bdc3088b030c3a361c270850715f114e668e8d370c3e18548e343cf8c3e09d454791430a720b641e7861d0c26185419880e9134a2bfc12a8c9107a20f4c3e0804f15e60ad42068c45029a42ca29cc0850c2a46e460143e78ce602f2044c0650c3e0cec1a7818d011a184c30a83e700d214e4025862d05b21a141a484b5066203a457f83d3017a19cc3ae86df247602242b68d508d0b34f4325c4b503fd18b604d861f0676344469882308adb054445545398c3e185413a8a8f05b2450c1e784b5237231ba1e7c615079d0f9e04286151832307463a82d9079d0f5e1289190864f185454a816515ad0af6011801d05770f0c041421185ae18b432b41718842036a07ad1d5013d02ee04180b1809a012c3e04089896a334c15c8d0c80ff053403f4085810a19040584085864e02c405d80890c22185404291811971021605d8cbb196e087c30980f521da0f34058913d0b921704042854f214e2534490914f22e503d619380b10112184430a9181057502c605d80b1064e32f2058c539016245d41eb81870c2643b404c80bb0112170430a85cb01ea1a6466040f58c2643b404c80890b8218542e5817107ce02ec03080f482e302ec03090d301eb32ec8ce8ccd01ce106405e86710ede1bd420e82bd165502c6309853921da02ec0308171016202e407a8425165615b41a0835321a632fc65d8cc1196e084401e821f0de505c61a786130a7243b404c83cd0176022430a868517e6330468180e721a605c410f80fb0c951a1629c861321da026404485c10c2a172c3428699a1a60f9e0b8802f07ce10942494685869e0f3405d8061199a32ec65b90a70832039c10f841d16560d4c65f83af0386467c00582088a731a141878539064e02ec66682bb1976330c6608cb70122105434c819101ea120c64b4699843e039c04b80bb00c2184c30a80bd0cda19c43bf876f0cb21aec34e8699192e0ae44ea82068d33087c07380970c26185434c802d10b91a6603780970176018434c8c7b00ee32d401a803d039200cc1a88cbe8d3302240378ce88a7314e4342d175064e0aea117c22f196519fe69b8d110ade350229cc30f064e0e444d880bb199a330c65b8187012202ec65d80e70a71193e15c812e8c9732a464582b902761fba2b6c5c10b96123a1f1c3d112b90f5e41c86dd1a210c9e04491508577) (q (ReplayFast.packedGroup 6 0x178423c44758bc211d2238c5e108e111de2f084768aff184c2bf45818c2616022bdc6130af5020e03480828c0b177430242f98c2a0be217ac61505e90bc630a82f08dbb0254849416b812a05aa0b7c09502dd1b6e04291e88d9b053c91346af81de249a10cc06d04311ab60428c388d3b021461a4699810a30ca347c085185d1a160428c2a8cff0214614467d810a3072339c085183119be0428c168cdb0214609465d810a302a2dcc085180d0f560428c02865302146074311810a3092094d00b08320ca205ec12906223fd47c985b920623e4c0c19019011a0f5471681731e4202f40a7904687af1ab411940bd81f203a40358135033e41a4642821f037e09fc032823323be1ac435785370ede1e0432e866f017a105c83090bf20ba19f483343d587aa054482343d5809601ac455431182520f5c18883d50c97192c7c343d585020f547ba8ddf1cfe3e0410f808b04aa06fc11982350c0d0f562ca83d50c8d12de28a836287ab023414082d9037e05cc1ea866d046e1ac4357876f0f02197435e84b7043e19cc10f80e70cfe1a1412a82a08d0b052c762467f80ca01dc01a81188ce7397412a8606896f05d46d2431182520c447c3902b02e63c540a78173096e3c52188c3d702520c447c08fdb1c1a063410f81731e1a19cc0a790168ceb146c019467381f201ac09a86730296408a339c19f204a0cc40738673036e1404811467381ce0a04349875d0d8246d229cc65d0ede1afc152431187ae04a4188867307aa377c33a8ee9029e3e3a1eac1bf011e0a0416c8173046e1abc3c086bd0a72053c71183d5236d14e614085388ce73dd40b98f03029e3fb2188c3110ce6377c33a8ee9096f03e425b4675843e039c1408145237e19743b786bf236919ce0df8065011e0a0403582d9046e1abc3c0866f0d7a05cc33980f9026a19d4073821f0cf30cc433c467d807a0ecc03d467985020a9233ac19f018603e4029818d0502024c6168e4301d202f420b8e3908fe046c05488650d9919ce140808f037e0b6411b86af0f021af429ccdbd01ce087c8da4311811e0a040358dff1eea039c0c682d9066205cc78180f9026a030c0cf900906221e04357853886230184337868f0db602f418884e3036e052c803467181ce46fa2b6c2ff04e10f5e094856d1f0e0f5c325c1751d4d0f5e1eb902a8adb04a42b6864b1f02191c1eb90168c970a04035808f037e192c3388e7f04aa08cc35787810d7a181c10d8f8f1eda05440278c7c8ce319c40ba8eb08ce319b40358151026a457c327466d81f2193e0ba81731cb9181e14086068c97192c1eb8f8e8c9703ac03583d700fe18b60b98f1c8c0f03a4198829e8adb3dd42ca8fed07af012c035856c846b25443574129825208d47fa90311f2640647ac83d70b7305d475b43d79f2603dc0c5808d07ae012c0758069231a16e21ebc0eb07ad16e60df827f00ca456211ac2351f0e3f8c8098f4f011a063416c80f700ca0a2c0df82b90b7108d611a86070c5a3e04323c1751d3d18b63168f3702ea39aa316c1bf011e0a043168e7f01c6095419882330d5e1e0435e82a28c5b0ae40c881bf011e0a0416c82370d5e1e0436d83312475181e7ba859582ea3a52194c3c11ffd08d603480eb009608d41948f811e96463407582810ad619e43bf86bb01d20cc490491908653165479b82b9032206fc02580eb0502181c3b783291f1d181e04780eb0d620f5c119432980ca01a433e832922823ba22cac1bf011e0a0416c82370d621dbc33e804b01d601a48c6804b01d601a42b58f5502e6450476a456b831a019415c921c846b08d47ba44b180c6452a11ac04b01d601a48c68f4501ee018c0c68fdb05b203ac140914b0a7104a609482351fea40c47c990191c5a039c0df808d043e09fc258453b81ee062c32c877f0cf22b6a258c53b012609441298fc500aa2fea11ac12909623f8c7ed8dff1eea3d1416c818d01ee05cc7818c6900a6023c1408237046a06e40de825103de3ea229cc08f012608dc11a81bd04a2455c7d444b1851612c415c8f371e9e37447a5808d043e039c16c81bf046e1abc3c086bd236912de0298118896312dc6ef8f871e6e064490141298ad614e42588fe31fb637fc7ba8f451d2a0a0404782d9031a03dc12a82350d621dbc33e80610252050c80344b1857212c479b45398ad614e42b5808d031a12dc7f18fdb1bfe3d1474a828105b2018407b82550b2a08d225bc18d011a019414584b720263d3c16c81bf01ee16e611b8595a3461ac225bc28b00ca063404684b705b206fc11b86b10ede19f434e85b9043e374407b812e896f0a2c0c68f4b1c1a087c25b456b9fea40c47c990191c5a3adc13f808d037e087c07382550a7747b411945399eea377c7c38e7f1f020194145821f011609545b044b781ce1fbc0a190228963023414582b91e9e37447a58e6b043e039c16c81bf04aa47b411b43d5a056087c711434f8dc21c1a03fc04d00fd02ee86985c10b9602ea044c089069e066c2e090d322b90d3e8a88088865303cc09c8126856b021461040bba2a2066c24640b18ac20b32044c08922ea0ca4044806d010a02c461280ef017602141e58c248163187c19d808922ea01b404286110c2618540588c2f1a6e347429c833105b2012c0758b0315fe36242c7869915f902c6044861f06760ad405880ef00da) (ReplayFast.packedGroup 6 0x193e26d8472896305d46d286af1d110f5e04680e902ea369432781bf009a054c2588e890596229c19783d704a22aa2258c1db04a609cc45141299eea04a47ed40ab817a2cac2588fe31f0e404c70b8065037e02ac10e8fbb13661dfc55649b380aa00f481a84090a660f141c5894d806207d23bfc0f717c603940c1917b011a060c07b8be317c23eec82083b3076240d481c8055136502ae5f180e5030602340558aad01ee2532055c0ed050a06fc0328035007a40d420480ab04a208cc3bf86b123b614dc6469225217e01f41ca903897c7051409f8f150d9a3d3a556cf4f0d9a2ab25f0c3bf078a40e481a834323f62bde86e8014924f107c22244b196561a3c05e84b11fb6346c7c08e0d01ce2bdc78680530d9a3d2c0c580f701da2a844938be11f61249e09f892718f52bde0b98f8089632cac57b80ed0962086c10f8def00aa2a8402a8c2d0d1e2f860538b0384de189a550c0ed081602a2258c0ed15ee2cac2588ddf16063ba44aec053154112c657b84b117c2014c4ae4be197c62f8402a895d81da25724d2c9a50cb12f9e018838a97c705140a58f2e960706fc13e81450ce225c432c8f6d226e01545814be192e205cc77a4b2b809603ac8664af782523dd2556c1731e2916d636c85b495432bdc2cac0e90b2912c607680bd02522ab40c18be1154204dc3668dd101ee014c57b81bf04fa12c2550c129155a2f840748c2d0d1e2a845958dee97c3014c0a99176955b2f9c5f18be1026e06fc13e804b02a22c0c0c186b1235a05cc5568ed497cf03ac5f04be38f822f860b98dbc96c306fc89b823705aa0c8a5a8c2db0cad257607381bf04fa029c128895c965701544b980a9024609bc591c4db0c4d2c8686a81f6963f0d441d44b0395ee08ca4b8c0e704fa094c4b84af784a2029a579c5f70c712bb607c813495b7062c556c0f723f52aa60f781cd0b012a860df827d04a625724f5d0dd23f516560df827d12b914ee86b852a825314ec2ca81291bfe08844f54a9b8a660e324f5c9eb1f512a5e38f84b8951f0cbc1664a89877a152a4f5c0551a0e341407680a7015209bc4eac40b0c4d26c616a832f064514ee05e81291bfe16547f680e904fa05cc78180530d9a3d1409f9007136209441298fa90a7601dc01e8ffb0a6607c24d8c13f12e23ea44d8865900ee01f401e83ab07623fec7ff89b38a6610241a8838a936303dc4d2d1930f0d26061a8838c92e7014c4294971837a00ec11991d300ed04a62ca80eb0f823fb409b80e9030609f404781511e8a018c07b89711f5207fc094916092e309f412981bd096312c4119495da3da08ca1abc35706aa17524a9c5f712a313c431c494d80ee249e32c919323f52486026917691571e1439b850290cb1a7c86e812e90bb03e442ac14f0231214e07680a690a3472c1cc4839831e458a1ebc27d07ad03d604580f4869b01941a6420b80ca082a31ac6090c69152e037854a8fdf019c8cf47c5830a462a3c9c08f24351e3e20d8c4c8f1b18248f2478b8c1242623c4c05921d50d260348348857701bc15d4787830a2b6a3c0c185240512ce04584b28eff0a148ef47778c1e324a3b7c08518e91db602c81ee8ed3182488c47638c1244423b0c61521e101ee030807a80ef018403b407980c201e203ec06100f915de30585768ae7182c2b945718c1615c225ec60d097912e630684b88a531764294452b8bb214aa103c065040d027e045809e8467023c1194169811a05a21cdc06707350e66033839887b302441ec439780ce0e5a1cfc067073d0e76033839c841b0194106420980ca0822097c063025d04ae031812a825b018c096412780c6049a1edc09107b511ae2ed846a88d3176c2344237811e08da1eec09107b917fe2eb85fe8c63182431842dd8c1e0b7225fc60d097d12ee30684ba8ebf183484d42e38c1e0b8a170c60f05c10b7e30782de8c07175c30144678bb6119a319c6090c6518de30486368a5b176429645258bb21492293c5d90a4d01fe035807e8ebb1ddc3b4474b8eee1d2a364c7770d911a9e3bb86a68e7f1ddc39f475b8f0e1db2384c7870e1119263b786488e731dfc57646eb8efe1d6a374c6eb0dd11b6637586d88d731bac35c46ab8dd61aaa345c6eb0d151cde39c87368e4f1ce439347178e721c5a386c7390e191c0639c87008eb31d8c3ac474d8ec61d32385c7630e151bfe3b186fe8e831d8c3a0464d8f2619320e2c79303891d4e3c987528e8f1e4c3a346e18dc21d82398c6e10e611c76370871c8de31b84378472f8e5e1d7a396c75d0e591c6e3ae871a8d271d7434946458f02191234bc7810d2d186e3c7861a8f0b1e3430d476d8f0a186a3b5c78b0c351d963c4861a8b6b1db42da46958ed616d2326c7650b69071634a81c4802b193400a46498c920052322c64500291f06075804b22ed1d9e2f9911c8e0f025c87e4703812e43fa37ac09721e51bce02e90b887c302641f040af812602ba055c09301550f9604c83e48afb184c2be421580da0852109c06d0425085e0368216849f025c1274247812e091a124c0970491092e04b824a8dbf025c852424d812e093231fc6110c7d18ee308863a85e7185417946398c2218e231ec6110c7911ce2f08472875301bc1d4413580d604d2040c0690101021e03480868153024c05440a78126029a056c093015914d62ef853488f3))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c16488348daf032c06487fb067220ec41f832d0bee1814426888d055213240b282df0dae1c9c40285a70976314e26f8638900b1fec41d83390c0a213415488051119259601b8076907f009c0648135107e024c04a880890c720ec19c8027019204d40658323107e181441a483f829e20fa41dc3390ff60c0c4b2883b22162134182886292cb1fec0648027026a0ce41818867109a0c345fa88a08dab1d6436a4867859218123fbc76b0e82149219cc3390fee0c0c43386250675219e3fd87f706062fd441d484f8eb215ca41dc867109e0c1c41d4867860a0c344334887803200a40fa487b98a615ca422c093012e09d23fbc7fb0672221c3fb84c1024a175c307875b0c361b1c36c82df02ca21ec42248918c1e1d6a443c3390c4a024c04b887f04ea1fb42c3882c90ff026404b857e90f717a416148238c1e3462404c9651f15201609288228fef0aa43fb433981921fec09280cb067231fc404884505522014181832d100221fc42fc5e91a4920164228c7f107e0c3444889a510fe2014049809705b23a840bc8f0e907f024c42f883e90871b44363483f8126025468d480981920ce463f87fb01962024283880109be0cb441f816510862012329c6530f2d210e049809502ca210c443830d1a35210e0b284c90892126c25d87290db21ddc21f887a907f210c0b28805093610fc41f484990ae0b0a404c33918fe1fec404884902ca2012404c81b02ca17a463f8809101d20160498095100a3baa404c49718d62022692c2c30bfa215e32a877c9047059416f86530da520262618093012a112424b8469100b05ec74043398192009c3fd81350196053c19c8303065a2004409885708a611c469287f70bae183c154881b0992059425082df100a1b641bc837d0c3620242c4882290af009c00c8120900313c4283433990261fdc06480270ff604d40a78165100203240138135029e0ce400c82ff0242114c2388095012e3df40498e77003200a43f6809d04b220247b4838103ed0ce601380c9026a053c19c87f71003215c4004d3589c212ea43fc87f092e2222424c843092e2122698c2ff067d34b664b84669a53189419f4d2581260254691cf911a4305d47594d1d8e7a1d6c2d585268c0b17cc3024d1b9dc605ec73c485f82e605d472b48578126217c42b896582ea3aaa42fc0951f16215e0d883050612215c4d2885e92b725bc4b2836912b534662c3822d0f061b3c16e41d583aa075c2ea4d17811e09f48634d15838e084a688c415068e14f41cf4d0f8a7a0e72686c19905de448a685c5eb0c65341e0e482468f231e443b84d05a14217fa163c06b058d14ae286852a9a07337c06d809521c933fe1698cfb8be633aa678ce5f02863922676c13b02923d42675c2cb0c090b1e037848a857f0afc2d482c699d309fc1418f0699cb016408f4ce38ade0f622cfc56f0b3d337e04b829301b5336e07980f71c95335e031916099a7017429981f499a306f412c921681470bfc0518274846b09f414f8235242d332e13e81bd04a608ca65fc0d9018e084c00e80829933108c64c4cbd830a46ac0964cbb83320bbc65ac293064532ce17787028e6b132c39a85028d13135404e83f90d1205fa658c30d0c02425c8874caf84063f9a655c50b0a4d32a63a3873a99471cdc3cd4c9f89ae189a64ec4d708e1048e07d9122823b048c00d811c99370b243024c9986b20ea21c7c73f0ead0e1e1c3801f071d325e38b8784992b1c4439e85250b5e119a649c30705c132461c084769917114c23a4c858ed61d642bb4c7f88a611ca63ec3810a6931e612182f698eb144c2bd4c7386060bca638d0f90bf931be27084bc98d71c5c3bd85fc98d317942fe4c658ee617f239ac7330e6a1c443ba84690b4e17f2630c5170a2a00ca62dc2fd0c4d30ae2628c2a98ab1dd43004c538eb21daa626c2430af931260e48248988b47742fe4c398e461dd42fe4c35884230ce22180da985f14342bb4c2b889212fa344c70b0d1130a603286f9239a44848e8800b0411309604884150e71308600d81ee983b015c0544c1980b207d20b3c39902ce01ea60bc5190af5304e07183ed008603d2607c16700f1302e603903b076640ca603c3af076240da601cec70a7a3b025ffc0e501c236925fec04b01512fee04a84f501b62fe6010816a97ef065c8a64bf58bee18ea093c1910572049a5f9c15d02692fc601d807a8ceb147433a435b86ba0d6c2ea422f811e0a1c16c822e97c71cb42754be1883e0ea2556c45308e12aa622484b8936701ac0ce80da934b17dc278863c90bb016442e4971833e04d2371c6e30665257626187648d631ac48d6856a914f0a248e848a381b21112325c1a10645191e18b80da8c5b114c88f412986860e5a055c0ab205602ac09490168b2b0d5c1c643d78a261602094c0ab1f1e05d40558f8f01563ac409480ab1656388c31680ed043e257205ed0890836421a055c0ab0c9602ac05e812904fe03a41eb8f811cfe06fc12a82330d6232340bd8ee90d9a3cdc2ca8ddf043e00dc09f80768b2b39fc0bd8ee9009a054c258c0ef22ed0f5e1eb864702ea087c07481731cba1b3473580f7027e25c474484b1007a3af429981f104a21652258c13f134a01da1ebc64707ae05d42588e6b0d9a39740a38ec4896305d40a08ec487af12c41eb477f81de4332258c21b0961) (ReplayFast.packedGroup 6 0x1f8a3f8c025002e17842ef838d190d19ae06980c1088a0fa4036801700461fc477f8f2b1e221064073821f0cd62ffc79383fd07fe189c72c82fd01163b5412e81ef1de52ffe0368eff0a7a0a3420c806b1da6034c060844507d20344067805f0042008c048834707b215942b78f0b049209448a3818b02d63b92335c06d1dfe3cac29e828d08320fa406880230cd63c9c1a383d90aca15bc1278f0a8cd701b477f8f11043e039c795828d07d2034401183ff1cb2022c76c82471e1609548ec866b09651fc61f483fb0812101c3138ecd0fe23cbc766809108222ffc76cc0cf004209448918ed51ca605d476f4ed580d6017c073821f04fe451c15086bd0cce12cc674c1851c911fc6036806b00be3bec7658f031c9e039c6748411006e1fc4128818501e91fc60368f071e06034401182470afe3be412a856f0fe13b36036806b00be0bf45ff8efb1d963c0c72780e5030a33a4208803701ea05d412a8edd05d23be25ffc06b00be2ffc76c8f191e62398c073821f04fe04fc0c28091082200dc8c44bff80d601a402f84191d9a2ffc76a8f151cba04fc0c2821f011600dc7864ecd8a7a0a3420c80d100d6017c0118091068e0f642b2856f04923b347288f09006e037c10f813f030a3c3603b8c8d1c192a6e3018f0d0ef51f66012801715351cd63f187350fb13aae037806d1d563faa7bdc17b1cfb05cc73e4f75827e3b5a176c2ed0565324622984db19213db62f28630997b0ae41458cbc8ca319441cf4f69860e44527acc021002e04627aac18b22c52fe60678bf89ea70cd41664f4f8bee2102790c0d3019e01a430884fd0d393ba66ca8dad9b2205d46d64d9582f605cc6ca4dd5802600140b34d418b1635026e3c06b00d23c82676c4c30c69220e32c916b072d211e4238fab04423f92423c21d103f087c7de480b8ac2200a3e6c06f00da01a46fe85599f4e08847f041b5836a15642f98841101515662b08803092a205a0dac1b5026e15842ac47c98436087470c455980da01a400b80230ab607d42ac8e011f5600ec40f8fe5201a0884073828310d201da2acc017004617cc2ad81f50aaa1f342ac821d0f9115660348df1043e15623e6c06f0f9a1f741028895108e220c81d489580de01a4723853d1c75220e00b802303ea01bc07388471fa2207c63d8869a46e0a82423c7d5004a005c1d7853d20ee21041c641b5836a1e9a3e4c06d00d2380400b80230ab638640fa821b1be1156600b80230ab607d47de41b58ab615642f98069002e008c0fa8869108e220c3e481b5043638623e4c21d0f91220e03580691e8204fc6f8486f843e0524778484790de158442348819b8e04f46d9486f8be62102434c01700421ebc43788688f5f01b403580691c0204fc7a345598be61814036806b00d2008400b82c90ab21ebc7008f470f4e04ec782886f9082047a3d7c021002e210408f88690f6e1ecc24a85610f5d21a6036806b00d221a46e281491d9521a60368069028604f46d845598be618141648ced0ab22106037806b08a6123a2acc8410ab2211c3db87b3092a1eba423c847093a126443748479102128c43448419dd2375442384991106080c4204847908e080c44a4dd58fb612643ec4dcf80de01ac0348dcf1b8637546e38f4b8a7a3d1610d87dc99db1814676806b00d2374c164806f0042005c2f9848f08a6047c6df855502723ba2676c6051e8a0b24037806b0042005c2f9848f08a6047c76b8ced0aaa3ba2676c06b19da087c3e44f458592155409f8ee98f463ba43d54f3780d601a46e4ce2502823722790c8651b6a01ac0348f1d82723722432c13f028a3b3a3e9c865041906d63ed81b50fa53c3639b84cf0a053bd6184876306661ba43ce4ee984061eea771c3191dc30bec19d4d879b0e1e9a763c06f00d601a47a9813f1c413af610f821d1f693ade1a68eb180260e7a755c06f00d2388410f90289d4f09fc1a647ef8fde082274dc2fd05e53a261a183ad072d39e60dd8e75851a0822735c04b01d60202721d0db075138b62a68d149c2f0d4c1f04e0d8506038c8e84705a23646121ecc3d90b3a1cbc3824169896a05a26ffc0630326431a097c191025d377e07580829ba308cc35a86e10b3936f628c85a90b4e305c2be83cd045612e488482dc9b1f1dac3ac85708e4b1d643924d8d9192044c52a4d89804a005c21f84390715361e089880a903f207c0f087c89b0b1dcc39e85249b03132430682a902ca440a6bec61505f6189a6bcc5f50c7135ae2c48d6a9aeb01348984d7186d635be28685249ad70da42924d6786d632526b1c58d013a35863b5870b07f1357e26184e10971356e2c581e10536099a6acc057015d355e8278e27075e414a6aacfd91fda15bc7f94d518bea18ea6a4c25d1d3535060f0852c9a7b0d1c8b34d3b8e2e119a69bc75b0ee6180a3f6cee102ea395236bc6d70fd934962f48d1b8bae47da3f6c7fb0fd934660498019012e00a40fa82768ff70bfc42246d78dae1fea544c4d718fd218e0ba8e4c9027175c186878a900b177c31346d78126025c04a86d710262014049809504b2094c73a46d784a2006401481ef0dae204e0b28812909b1124234483f8bba114c63f85f31916123c30e8a88901f1ea4089880e90770f442bb48059ce609747bd46d78126025c04a8e6f1eca09547b343398192009c09a833910c6)) (q (ReplayFast.packedGroup 6 0x19ae2fc84928ca3097404f42e9845a42320f4c1e91c420ecc82541e987620eb470f40118022021626f82c68047039c10f827f0e72335c32c800300ed00461d5866b0f6e00440f483af0762008c328850520e9008e00881e9010a0ec41d780d1019e01b40358023209a3d7c7fe8c0701ca04fc0c2821f04fe253c82f833506460b9c17290771f32407420c853d011a079e0df834c804719ac00881e907620214036806b0046079c7a88f471db2087c13f8f4105d23b4c736825d0f850ba603583b100da3d1c0dd80e5019e017c010801705fa048c08c8f39026e02340c18c7b0cb245e4418873883cf19ac00881e907621cd41d580cf00da009400b80230f423f9476c80e5027e06147de803b043a06ec63d86590cb6197c89b86970d2606dc19782e904a20bf40f381230a423e241c5817508123aa2174c06d1fca3b4c1808ea905aa05d47c482e9202a0a1466847a18cd600440f483b10e6a01b401180e70f421ebc76c81851f5600ec11080770cbe1a4c0db832f06623fdc3e682fd05ce3b4c7bb81751d2d1f3606880cf06451e8600881e9043e09fc6d683b10756009400b838b0aa214cc3ee87a1072a14f43e28fd6810b0eac1d783b1010a225c6b64085810a189a37ec28523b107a6008806b00de1f347b087b70cd6209c09f80e500da400439a81e920de00f437e8077043e302a37ec06b00de3d840c2813f01ca01b480080d301a2033c060805f004a196432f8693036e0cbc81d827f0662418c1958bfb21063e74612817520f63b0c1ff83e083d301ac03787cd1ec219ac008813f01ca01b4800802306ca3b641da8fd10dfa00ec10e81bb18f61cf432d8697207607a412f81e48f9b01ac03487cd02b63b1c75587a28f9b00441d987b70cd6209c28283ab112a1f343e88d890ab60b323e8c0e70872141404280d301a2033c037806d00d600947ae8ff91aca41cc09f87810572087c13f8ed50c4e416c75d8323006e0b9403b83e120361964836856f16c11f36042806f00da01ac3e68f5d1ff235943c082b90c4e0cd482d47cd88720214068806f0046225c76c8d891daa35f487087cd0a5e091c3e887c30fae15f404e87df045a3a7244ac08500de01b403580231a66302c7f08f4d207e189c76c8d89028603940c2828d1f72156c10e894f1ea640ba3e6c21f0f992216115908c904f0eac0379081076641c444285068f7f1e448ad4651804a005c23784d9071100463db82c700de01b40358069002238846fb8e2502b63cdc27886050f7e1ef42f2915b09361dc43d990951d9a18c429e87ba80231edc3358dad0ca20eac03780690022209c76a8da3075a3682413c06f00da01a4012801700460e2c76a8da31b323b642a88d9d1b523d2c6cb40118ca20eac037806d00d601a402f8025002e008c04580111bfa37141d6818501c237ec6fa8e0307163b6414184190ab6378c12e8a8f2341004632883ab00de01a40128017004600441c58521104e038476c8ded1c2a06ec020821b04ba09fc0f382a10d2e1af2413c3ab002e00941c580231db215446e78827011601a402f83950a7a386c6f9818501c209fc10d825d228d00460378069002222547188f018a7a38da008c06f00d200447098ee7875a3852008c08b00de01ac034805f04fe03a444a8e311b9a38dc0a081850832335c44d8011073d22561d680cf00de01a4010801702ea04846ee86dd19391946037806d00d601a402f8e3b1ba638040c28ed51b4e022c0708ee71c660d0c70c88951c8e09fc20c86509dcf01a41d5806d1c02009400b802307163b642a88df11c3222547a24ed58182005c0544ed38182005c0534ea7a3fa0822722c21b1d4d36e62298c9c9b5b10e43db4897804a005c2f085df071922160128017080e11bc1c4484da33619ca40bc4c510991fc626d8aac8f6f1cd440b466b80d201bc3358dbb07561edc79683b31e4a01bc012801715120e245fc84090fb73b9c0ba8e5a8f6f1cd4335806900de36ec0368f010fb63c4a335c7b707620ebc1d588850fe201a42dc866a8fb7087c3ed488587561edc1d783b11512009400b8f29071210245fc87e39cbe05d477547b780d21edc0da8dbf075a22146dc47b78e6a1edc035806902a91ede03487e3075a36e444287b7094e225a442c0690756009400b8a89071210245fc8dac8fc701a46df473580d213fc3f188850e6a36fa44dc6f7239a43748e8800923f51cd627f8734910b13fc0da80d3019e01bc03584a1092a22142458f4f09f91cd60da8ed50e6a1f8c0348df100da38040da8017004607d444a855111352a6e28685830a4d21862e785c3091d1cd6010801702321f8c0da88610e6a128424a88848e6b01b40348e011c32086c39a486180d601a40ad83ab01a6030422281b509b62a6c556836510c2128430183b90e021dea430c1b110c12a6e1d580d30182111426d8f210bc2189c0688025002e008c6be82ff066a029c1238a9b08e210342e7857d16292a6e1d580d3018211140da80cf00d20e042b18ed31aa213f47224831872a08223f1c7e307622a6c41841e9837609fc01d80e5027e01dc32c865b22f21a5c0f482091df3142c2924edf8516253a76cc533183120c60da88308fc706d43f18ed5894220c23f1c1b500de01b4800903b043e1f8a769c4a1092a2214766c5f91081226e54d889a97ff136c63f47e39536) (ReplayFast.packedGroup 6 0x36b4508816514c10e3e50a838f14c937562ed8d931af237546ef8a1114f2298453a81650892143c2f38c2b0e461d7415489fa9bab28545418a6514fa05942f38f02871f059461542399e2617741e6822b1bea176c7a380d904720a4c58a8561003e0d4c21c83fd07fe15546ea81f5242243841c78f149e8f093c0188f45885a2c521c7cf0d1bbe0e3c5088a6114ea0c1c270858f20d53b1e76387969e8304c40194f378eea31a279ac197020205aa798c49718893a763048e9c9e5717946538756871f29ec52e838f147d3c9e2f98488990b143c64246b3885a1aca790c4491abd3c6601982b108b6175278aca21145228945118a1b145a289c270836b0b1e41e2789c5f10c710e3e2c1850d071e3402786c1b114dd1ace17e86150d6608fc58a801f03ea3c32788c2eb0c793c3617e83ff04f13c2e27087be8d67177c3594f07803e07d2781cc2b220e17fa780c2fd047602642168b15004a3c041fe861521c216fc21e86471d353c06177833a9db31774313438f871e15da3c8c7910bf93b560e485349da707b429a4ec78eea456a75ac5d70bb6296a755c58f0aa229b2752c05d04f13a763ad8e958ee6456a73ec3bf091532163058c849ceb1dcc6344dad8c361dac36c87591b59391624a8497173538862f985d491d306ac47448038022200a70fc1f504f1386e2ec8dde9c1b073c148824e9bab29ac6c98dd514dd380e90786329beb295452c8d931bab17646ea4ddf8c1637562c1850d1909373e30485e5188937362f285e9140536b62bb85b10a1a0b8c5084da9942a324c5424d959452160c5124d938c1e182c50a4d89859a35326c2c495092e28f26bfc6090c162a126b8c4970932233a1ecc41507b1358e26a8d62996317b46584bf3833e2fca117c18d045d343e0458e0c8d131634344452b8b0614aa328c0410ca105a60c781689a03160c6b84ccd8832343a637c4c318dd1e4e14387928cf303a433c478f832a1e3a3c5c5d70f15330e0e882149983066c0b54cb986121d8a1a4c0ed015103ae07583488967037c259476185f61d8265bc08d0c26024466190ed1982023c65c9175196e33342e485c11a01209e0cd882685cb0a4c1724d778096377a699c19b0db92a860298aa08dbf0a4436f4d178a1e15da3f7c53d0fdd340629e854f1051223e304860d111d33462e382f0994f1dd42ff4c7b838e4612633c1e10b1632aa603c1e10b160894655873d0d492ff6016801b03e92fee07c801b005e2fe61c68bff07152d860e38214951f039c3f7495981da02b2303c2530c0d1fbe6ea87ee912f0164090452b86de14aa44ac4d708e520c61b7836b12b1209e08491228fbf246c09647dd83760a2c10347d981d62ff23ebc04d01f2053408d41238336048a3e8c32d06560bec8724707839e1c1a3c0c19905de45322acc559043e1e023e6c01f02311e8e1218270810301441e480808f3f162429243f38bce142c6c285fe85cf13341f940858a1617fc3b9873d0d42185c292405f8a7a39d2008c06b00da021402f801105ce0ec47a380691ea2087c0868155028a1e8a173c06b00d2374c1d68dcd05ce05ec6c9470f898a112423346f583763912359c3fd0c4d0b9617286f48ce306143e845a183de14d21cad2170d66345a093c08b01223a52042c12700220e5409d805f075e0ec4086806b00d205540428a890f661ed422484c508ce1c3c38f8173097506d60bd81731d01049e0938395002204ec086806b00d206d40aa87bc824f00441ca813b00be0ebc1d880f300da1e7c6038ffd20ee19c413f84190a7a19648c986eb0d0a049c3df85a08f3f017c1ca83b10756034c0608445002204ec086840718fe01b403580690fb2211c0aa87a2872b00441ca805f027a0434035806902aa1e7c1738bf900d236523cfc3ad021a01b40348c8b1bf61ecc24d87bd0aaa3c043dd43958022017c086806b00d21f340aa879f072a10443dd8e411d9a42c43d98e3306ce1ec40bd83ff1b4d1e7e3e680690022043403581550f3e061403680691c0203cc70c827f0fa303a466b47cd827200423e1c18501e647ea342c19323f5196e2228a8907110b9e0608017081202a202fc05f030a01ac037818317f23cd202fc7c30022033c03780210cb60b9c3e6805f02d63dea02fc0d301820eac222814500de01ac02f83ff08161a146538d77012234cc6bf841500451a1603780690d0a189a3e6c0d301820eac222806f00d21a14008806d1a0205ec322c9d51d250b9e3e1801100de01b432287cd00de0b9c10f817b1d490b9e0a280e500720344067806f00ee1984361817b1d4a19e413f82a51d6a0cbc19182e71cf91f360bd8e928c8b034c06083ab0cb611143e1801108120ffc3224781843a3ee232dc0c1002e196c3c087c3002205143488c8d02f601bc0368e930ce23a9232dc4ff0f8600440a280e5019e01bc01081b702f6196c7bd91230f9a0b9c75a83311d491f3600887c30cb605ec0378c6700d21a1486282c68cb705cc06780c10042005c054840902d601bc7cb83b31f3919160608017014e05cc0a280e50072033c037806d00d6017c010826d04de0bf48918f9b1ed63dfc7cb8f731e6a0d1463d80f30c8a196a3e1c7c30021191604781bf0c891f0e034806f019e00840b9816b1bb91ede2e784768f5f136c23c47a184fe0a147024781887202a239ac2b90f01))) (q (q (ReplayFast.packedGroup 6 0xd4c1f24f2788a63c9a012c0252135417630485e50b12346a825d0e505e60a4c1244d378bae34da818c4cf0992297a817c5e109b635f2622c5d7188940662e882f09ff70d4c7d4c05b07152f1e2f285e7178d3d3e2678a70804b3d3c0124f8789aa133c5de4c73899e31ca59fc4cf09aa2cfa639c4d517712eb626784d514892c0e26a8a4687ef44540af8c72804b0fdc0128a58807f0c248574025807e156c0124757853642ba012c03f0aaa0fdc3ab8a510992107452a8a57004a17641e68fa914b91d5e01f855b007e0fdc2aa8f13079a15843ab49138b0a160c5d6475794ba29545208ffb14ae28c481783690ead00fe1fb83cd007e402c48985df1afa426c58184d90aa23e1a6efcddf04913e1e5288a5d131a294c52b858720313c0606b816a96073c045814913a13600fc80583f7079a294475a8a5b14ba29542c1843914a6130c270891314ae155c51884a11f0d40662708912979713242678bca9e573cac8174dad8bce47da682d0fb18d11e362c18d051add00fe5e08af307ee294452984c3079a2974270878d203200fc4c685871b5940661e68a410b0a36b62a8891314ad1e361fb8a5314a2130c3c64913a05e244c6d6500d8b161d6a69dc36b1ade34ec3a1463f8c4a05ac8724025804a026431f831f0642463a805c3190c7d0fde57983f69e6f435c6b74ed5a30a153a6efc5171da92f0620e8bc09bab01741c64dad8b1e17ac3184d8f889234b232bc49717050fde32b90a107ed2f0621c831287ef0fdc32b84d30bb60f345328d7f150a29dc4cb900b0b161e0c38f8f21087229ba32bc4d3007e426a1fbc4d307ee426c01f8657214a182c2ed83cd20b9195e2c39075210d0fde26983cd07ee0bec84d803f17823754286860b0bb6377c6c787650f0608ac39f871f1a02195c2f28f370aae40645198dad21c93cde2ed860b0eca1dd482546578bb61e0c38f8a691406112461585e90cae057c15390e49bab0fdc84d84d3007e2f0430585db079a1d943c187750e3e1d4c85385510aba3754634902f206137565408a3f0936445a5e0c3cd0b0e421c4cd85df1afa136480689910e46125c79b43f78c16134c2ed83cd214a160c1fb87650e7e34046ea8e1b1782155c21c8a34a033176c153875d0892155c519500d931e3c844c84e1b8aae28fa6eac4d30c16176c6ea8d8e87ef160c290860b09a6176c1e6831307ca036406b802f1c3608ac84c82fd2032363c3b2898b201a0fda70dc4d31c3542660b59098a14b182c26985db079a426c01f90a50f061c7c85090a794c229ec790843914d5429684390a186c2107458a509b883a0c4a84cc32b05e9402e2698d7f20150fde30590990b1e29241fb8a74a133182c5278a7b07ef13441fb50938e8e1dc2844c50b0bce428a843c5830b0e264a83cc5e713f941d62ad8998a0d7156c5434f318bb63cc2696c5db1a59419e07986709e63132c798504ba0ce125c8255067a22e18044fe505d9b1e1d9439f906720b941a60d881a9118d419e2ab85db1f1e340483381e1125d419e4cc856113114176827905d0b1e29fc2b08d01147141765408c671281413e8cc899a9bab160c6ea904b887229cc2c78a6c9bab176c26987650eea125c6ea8bc189a6176c5e050418bde17648fb49e589a62792386c60b1a350fde1b785850bb61e143b28ddf0e1a1cfc1fb82590a5540d63b58759205d27162c189c4a063126c51c43618062007c1b0502f8a1e163c2b850258b0e16144c5502386de1e7a80cc36f0a1a182c2ed90138eca1cfc3cf500d8e7e155c6808a2e9783125c6e743f58f0a1c341fa49e589aa29024e3c9e50b1616244e349e593ca16345e049c58b0e16144e242658d6e0992805c5db132e29dc525858d06de168604e87850e1a0fda1b0c36106a616821c4c5350aba0e22804c43914a520f6008883ca00f01540544b3d89aa2cf25d8c4d517613fee2c28ff58b06291a7f1c2751fb701541a44fd78b1e36a27e2c55d13e13eee2c2858317713ec62c28583178539d664a8e749f53163c6c74fa78bce17fa7cdc5c70ec13e662c483f2990b16146424c97992e11aa668ccd10c791e365288a55143e27d45298a5b14b22974270858306121e32581c2fd0c2a09c413a842d080a2c0c58a85bf005e0bdc7c9c2f1033205aa7c7c60b0a1a160c7c5d0d70a4d00fe01f82fd07fe09d27c3c5831b9d363e305850d0b06363a7c0c5111eff17e42ea4f7d89b60fec20e847108aa2c5262dc61518b53d7e3088f5e921706c40d4890a9ee718b42b14f4f89b6114c7a74f4d89b63d327afc5f70ba93d7617f8ed88eaf1d5c39f8d6e9ea7175c2ec8a789ea3329c3694f4f87f611c243cc01110f13d361c084709e9704cc2454f4781de020a6fac02f003e047a6ead1171501365621b80da804b00946ca4c2f8b0630ba6d6c15f185536a62f683090c6536560698b148d6717e424442398bf2153a01fc6b3007e08e21c7c725097d09a62fa854e807f177c70690ed07d209442ae8f47018a035406c827b02da2c54017801f06c20d4c09080830a6a09ac13483fd0c4e0ca42dc869d239219f41ea91f52186060c01f80f4847308ac1e68df50bb608e46d68dd5071e377c5088a6114f6059461587290db21ddc4fd438f942a29941c781650e521b646d482e11b2a3c561818f0385fe0cea6d6c5db1b261e0c38f838f1bbe) (ReplayFast.packedGroup 6 0x7da11ac1bd04a608d2924c02f07150d5e018802f06ad491e0cf90b6839f073c1489184a48b30a41cc800d801a004c1a6524380c601941624af7858a49040318af690d3039c434807a83ef01740fb524185820b140c891faa47f17dc31c923d884a0f8245ac5d30b8e1232459d23d116a125c45949e193a2278424c88b6a47b129424f89cca47710742bd52398e9a1e6291ac45b091d45be2eb84d51d39149e28687410eb245bc2935109a21212ea427c5d9109d2a3e13f8a8e8ca717b4329876297df2fbc2c48bc8802b0d140248014a27f018489f5233a23608523e3c097012609cc3e35231882e3a22917c0ef00d206840b8522d812e0a4406d522b88220d1c1cb41d78496091c0eb857aa4470404660522181da10741ff80a9003e0f8290ec5130af9486e073807a86e71bbc1b952198a323132102c2050a813e661e6857a8f733e643dc521185520b02907c5f701a7034c06784fd058d371e1688dc6995332a42a1520d85520c14160520b8b061cf43aa8cab22df45bc0ed9209845609c25f1cbe307cd481e3db8534a03331341219018a40b174c24747c382721f0a8b7c58322dd480e30888049797134c5e54d6f8b0635ba3d1c2fd0f4519460718650810b17640424cbd80ca32f241cc08d1071226e031889a90df087443748518a7a214402f52018d3e197c03b800504113d560468f54a01b17648064ca38a06328c8874c978bb6325a68ec5d91a3947fe2638764a3f3059425d44f589ea18e28fbc31d0636036a8f7c4e10ec547b602891308dbf15f436f854ea3d737847b78f951eee3ce410e8edea3d3024c04c840ca3cf123c8f2d1b50919042e2e285c70215363e2628d8ea3c7137c28351e1883a11128d9d1b316c5477e18980888713145c1c451d9a2a213f289dca530e1e297a78ed13b1e4136d649784a1126d21964328f1d1b6902d633e80b507a91d5e2c684d10ead47561bb845508ed40562d4910e9f5b025404b90e49a93403c6a48fac86a702641a94fb39f66405475482591f793ece7d9825304ba3a827d9ce8b04aa3eca8e9c30705bd211e42383b883f319f404481f90cd9473e1828a02a0930b4c8245151818645428e5c29b045102d68a980b504aa19ca8e3c1c9049947160cb81010269228e06288a2984300b4610435386a600ca8e1c353238310741f051b1a3622c2c24d8b18a363125c8d851bf89be1efa7bac3e50a2a0d4c29a4389803a00c41c44145828a3dd46df4145827205146e94f4182aa01ac7a051bd84e20cec8ddc293049d21368ab899883f3184c0fc884ca37315bc119435f86be0f828dbc3311f1146d621383a8a3672cb41828aeea0cf024420a90669eb72ac455a8497157921262f2884918d12aae7ad8f2295332a645554ebd860e2a2a580cb011bd23af47d151b189422c1a8d7c1a10915455e50b822d150543f64dd8497136d38464e089e1092a2742701c0d707512c067018e1091e7108422248ef91e623bc2528b7691e7127c24b88f2804701940114aab96020c3455550f3a1fa43cc8ab8bce87e316141f84e038442086c6fb4b4d860e380c1704b2f965e2ce45a6849516a92cbe597849b092e2cca7adcf5b027638ba708cfdd1d7a38421abc2b306ad2bd657a830d153d2a661848307153146ae364879681ff03f407f85d486c711641b151a9840643da8d3c103091d468e2ff915b21b5467e4f7830d14093b1e7638f6c8c8f0c5432344618bca17643c684611d3922be8cf849b093e22ba8cfc9b7094e22ca8ced19d0936127c47a519d96fa129c482519b891e25c424451998a1a35aa8cbca4f098e29a28c8c0c501860caa681c4310886340a1f9c36507e546061b79180a31b13c46bc4ebf9d7e3f2a8c5ca4106d228c28a0d1410f05458e63391631ab546061b58b709a830da46a0443b86de10ea392c31f0c7510ee1b58b66885710ec21580da8ae315c439284bca14b182c26390a4a2ff0dd423b517d8b6612ea1fbc7730ee21c8484a83f709751e462f28790a2f713e431c439584fa0e5254bca970e7545be28685729e6f182c79b51638d721d128b0c1e11149457e24a836b0e1d45761b59106909f1dac286884e9b2b080c2a0442988523652883d13b220d45661b58a2e9a77125469d49c78be233aa4e2c9c5138d3e3e2ec8f8e8a57182c2ed90d70a55047e029811ea2af128c5bf515181ae11128a6c29b2115452e24e8a34a29311647af4dcf8bae373a8a1c4250625450638f84baa2771c8c389870ea2730f44892c4bd2247137c789511d85363bd2318c75b0f2a18c231bc75b0f2a18da385c60b0eb50fc622483d1092a0d9c23383f10e161c5288cc4df1af144461b3870ea18743ec2fe5025a04a430c4cb510788921d7a84ec449213934d62d38d2c9777112469a49c3977616142c389c297772eec2c689dea1fb43f48795103892e126c24f88f2a1ff17a42f38acea1fb126424e8b92965f2cbc5a350f985360cca6c2cd85147a29c424a8a5a9b0b43e46c284a1146143e651a849b14a52cbe2508b2ea1e7243447b8495120d43c615882f0a1d7179486dc5e90bce2ba2865c60d0c162992861c58d149542e604a809705e9429e2298f5e85630abc15880329f373e6c8534f459e8a1032859c3190c75429e18c863ca14b1e0c38f909ca143177c30a82af0a2e175284cd0d503dd363e3068d8ea0eb)) (q (ReplayFast.packedGroup 6 0x49dc727400789061e047288e5b238a05446c88e5f076204dc7318f3d199a001c6074f3d883206fc4288e69843e394a5aecb5d010d2d7e00f877e96bb054472a4afb8a7a0d0c20c839e83cb06f412981e495f345ec06d4ae9a1e623be4779103094e128448049cb8b1616244e547ed96be1fb2553caa716520c145744aa595ce2d741828b2695272a4c552830d15f52a4e184830715252a565538309060e2a5254cca9923652a8e551830d15f13996285854285ef0bf417b49e193c209641298e6893c3399412a8f3c916722cc4f0528f890e1752946c8ad0226263290fc07f190332046a643278bbe0c9a8c1c01f075131de673808518ed429620d87389eff016c0904f7b80a604826c4c5dd1b1132060428c80991302146444edb98620214602457580ae15d22cfc2890b3d0bde17b819905e13b4e0cd816c9d7b03b420588f295230c1c1848a90963b0c2475e4ad395a62c741828b4e9d1b16244da4e73803a00c41c64e0589a613545d748598b0a42923f1c4531efd11a6224811308d1025611680990126025c04a809d1d3e39cc1e8816510b106d60da87e29bcb136c1c091e89b370df45564d3d84b2095477843f9813a0fe2431c8631db5058e2088d3c82c305840b191668fb73dec3ed4d718126025c631cc631ae2365c1298d9c9ae3095412c8de68197032c06486d7064534fe29b839e98c7366c6f2825d1c09317e018802f05651ede26d83810f6e31f262cc60b0b0a13543ad4b19899e134c58c4c51899e2d1a58bc4c909a62c5a623c6110c4d310e2898c4c929b025c04c83d68f870e1476945718a2e07ac63e44b3899e1d6a1fbc31909f21b5c8fb43a7a43e12ca16bca5b06de293211cc3f714a90216042810d0c420b5c0ae81550472141c2b887c2847308e41d3894d0bba17846c281db010a043416b815500d605742db86230b7a0b341df81330912108419d827104f203b466f494d8bbe17744a68497184f29e449f81e1133125362ef83c9926e29ac0f08990874f08e42328085021a0b5c0ae81550bbe17742f08571079207c467083a7078a36121d3c6210a0e0f1424183a68793021408682d702aa057431085710792141c3e1c4830c42141c21f83a688c701744a6838c8793021408682d702aa15c42ee815d059a08e403585e11b0a0f242318f35188e3c0c2de85b70912137c2ee8a7106061efc53984f901da47da231c10d02aa17740ae82cd08ca188c24b8463188e0cec3c0827488c7177449f85df0f860f14670805503ea34bc0e384628f870f1461346818a86117c15f4463843e33f211cc2390bc227d211cc085021a0b5c0ae8155047204942db85dd0bc216f41668a5b091217a426f85ff0ee21b1423186230675118e2f085dd14b617a418187bf058629741548319141508e611c83c888bf19543a843c98bba17841df8d84874f067c03585df0b7616dc31185dd0ac630d42a7829506760b3211cc085021a0b5c0aa86210a0e067c035815d0bbe16ec31185dd09060b342b8843f0ac60cec11c829518690b5e04282d708ca16dc2de83a707860f248c18d44874f11946bb90bb02f6318a16bc3cb08be118c0428d7705ae05440bd8c5e85af35dc2ef85dd0ac616dc2de848f091a15341d382d702f6310a16bcd7705ae01a431185dd0bc21f0c34086c3188e06bc0d8817b03362cbc628833b01de34fc62c8cdf1d19118e35783cb08c5312e2ef804f03ea07240f8862318951c668b58718989735dc13a44639aee05ec625445f8c4203bc28383cb1aee020c00d8cc1188d02160a3808487ef07844c642d78bc2294a042c0850bba233a042c5df0b7e188c2ee85e1118635c446488c708ca117c231849b12a622fc468928b0bca137c46285571196456c3df80850ee60fdc39088bb05ae12ea945c5b70b7a0efc24452898722122269fc28d04fe34fa943c27f04114a162048c1ca507142c3fb528189e6141a79bc5831e6d462e2ef85e12316295293fc5dd0bc2361293ec051130115d62ef85e1130115c62df86231f5a0ce21c7c57107a215d42d7838e8ae316141e884c70ae136562f78d94a4f703ec6605209a412423264acc9518c949e62a79277a236461a93ac23f05ed2f9e00e8be6a4e7014c05752718bee13ec31e4857861a17a4908885722b539d61b384d10b1239d2937c425182d4846101921083f3187c13881f8a4ab2654509822d14f93db603080e704fa0f9a57fcf5704424952473c4e11ed908be312827483670b6420a856f045e2bfc0d988e690ab114c63f885508e12a5e2f2878c8f3f1314224850d06de1e7c1e88a96a4db2a2426b805b08e149ae18682a905b949a612182f505e2041c66050e98bb6230a73bc5190af939c612e80e321d12d7e0bd8e7695fb05ec0b98e70954f2d7c57e830d154d1fbe20c87eea4cf17bc101920ca4cb176c269875a988f05cc0bd8c469cf705cc0bd8e7a9dbb3b747274ee582ea3b9276ec1751db939de0b98e769d1b0a8c152825304363a32931c1e114f149464fd81e113053d5e01d92508d831a4c3604dc99b92052c09f8f56a4c30ec47dc525f843e480292ec02d0231496e015838aa4b3435460c485581f2016c42a4e17884a385a92bc1d50e05495691b829ea4a715242ea51eba23647aa928c22100ed493e05d8328a49b00dc03c524980364922925c2a905bd07de02e803306ee) (q (ReplayFast.packedGroup 6 0x63472d81691cba08dc0828103005e310461e81e71ca22c542bc928e831b398c11b80270042002400380db01ba30fc72781011c9602341a5853d0832060c6148eb682d3398c11b80270042002400380db01ba063472b8c3f1c9e0404725834b082a05a472d853d07cd05a60b486291cc6105401380210012001c06d80dd187e393c03281011c960234081834b21de39840c783dc82d3398c20a80270042002400380db01ba063472b8c3f1c9e01940808e4b011a040c1a580f10846396c877832d1cc20b540c7916902d1108e7318c3f1c9e14f411b80270042002400380db01ba063472b8c3f1c9e0404725834b08220f9e0c184b124890f7625a83e70e5a13b211bcc3f1291001e61f8e4f073246bc0038e51081e30fc72781011c960d2c20f84211cb6398c730853d031e079a003c237000e395211bc40f187e393c03281011c9602341a590c70e5e398c11b8423084a396c29e8703005a009412742378202392c046834b081e30fc727806507ce1a1c078802d1cba08dc12782d502d2108473042379cba398c207808d0696019433b834f218e1cbc2b28c75046e12d473084271cb614f42ce4237881e00bc00d83dd07b60d1c1a283e91cb645c472c41f38906396a0c6c1011c9630fc7278021004e0024731818d01ba036c20f8421083a396c7308e5d096a34444d8878e831b398c0808e4b031a30fc7278065011a0d2c0f98e9b07ce474439691cd026208dc72d8afb199a39641d591ed181d08de0808e4b005e00840138009090639843c784b51cba2f84214849083e717e429b8e630202392c0c68303187e393c032810502060d2c017801b005a310461e85d50a3214441248e5105f206fc16c8cdb0f2608dc128856f1cba3a6c0f381f31c9a43440f08e610c7a18bc5934e9b8206040420d84191cc243bc72d4cdb811a0d2c8ed92250832105472d90ed1cb909261278e9b049132f661e8c410bf2494a1a5c34b04f630fe0169184987718e42e1857a96bf087c90d4287850e25267278399a096394a143c03d068610641d6853707321bec33191cd00ce394c073822100f23934678912f1cae073c00382871ca1246e072814b00f11f7614491b88f8b397c72990bb01de0af472d8e5906860eb472a830b01d2252c7248185234a226c1cb42bd96be46d415e856b8a9a393a15ec4831cc604b67248185252204b20cbc28b041905de85e8e58801305dc7278e5304fe03a415e8d910796030c0048181826e021a004c1771c9e15ac73087d3030202340048e4b032e06647248e570f8a0ae43ee456b8ad6067c724456b8336392c0d08e5702ee393c15c856b0fbb246c72b81771c9e0af46c886af1c9a49dc3ee4181857a36441e581771c9e01940c083e721ba30ec4a48e489877030c5ae494b82a2021a4a4c1771c9e1f1466d8199197a395a3e2c18123f50af615e8e57033a06647248cdb0f8a250e86e87868f8b0af472b81a11cc2066407287d31c9602340bb8e4f00ca06043e283e68fa7106c73147c582ee0d2e727827f1ca50af672982bd1c9203940cb8e4b011a067c73081771c9e087c0bb8e4f051601940c086791cc6429435d42bd8fa605dc7278e6902ee393c0c08edf01ce394a15bc1d5049d096e14182a483a3039c7ab417783a205dc6c841d18fa6096c0e880e5033a395c85a80d500ee19843619185039e071c7288e4d0c0e394a12dc0d5007646ca0e8d0b51c921f147314177a16a060406180d5188230ec61f8c3d042e46140e78c7b0a6e00740dc81d303a20af47288e4d22ee020c72d8137075604cc7248f4b0342066c72b8e4b19b60be416c91fb128619ec34181770fc6476c37d894912961e4c1cd844904b60d2c15b4f4b81aa4614061801d22ee0af47a550b581aa461400e80c3219a42d290bc1411cbd46be0748e52a34b10647314e799cf2393285ac0d5230a071c7268d911cf3088472949eb833a46ba4d8c72d0ded1f4e0a58e5e8f8b073c7288289011e03548c281c71c9a007410b80c3219a36443e284190fa524560e7808f1ca11f4e2a68e5a8df30d6c1d4420d8322018c15c86f923a246948fe800f04191be6004800b0fa51a7e7318419082a396c72e8e7721d91a6e13982530442245234bc27d04a60a8232dc137027e04d472443c784fa094c57f89b1242d04b607783c70cb6396c20f812d0df214dc0f2cb5f216904b6034869b0d3e1a5c86e812d23f60ae40018cdb1cae07fc0cc8cdf1c9a39440f28e528df339e40ff8e4c8cb70f1c077828d0a7a106437c8d1115f60e7c72e8e59068210741fd80510cb51be637b86f921ba44848fd8851801e08221e3c3ab07820f1c72d8e590686106457d88510dee003c4f55291879603bc0ff8e4d24ef086c72946bd8786153465f83a88b3f061c1408738850f023c14391d086170a0c73142bd857a031c1e180310a9a0ea2151c56f04fa023c66582530d6a476c37086bd244a167c18582a2a36731ec7264dd1851237420f3c08f03cd32ee65d8e4aa097086c10f8e4d0d5e3642659c3fb20e91c0e2b2859c85cb09fc032834d218e1bd48a381b9037e1cbc72682511ca216741728cb30e061594175904a929f3924678894ea207088472644b1833a43cc09a801b1cbe0ec42588d90a1e7395479ec151181f36443c0c3b11cbd001e0c18189030e392c7308e5708fa12146208c3d000e) (ReplayFast.packedGroup 6 0x4dc879807c801b001c0048135000a03146208c3d001a396c23f84870e09003609b8e53000a037406280b31b22003432c8f572365003609b8e53000a037406280b31b2245ac72a8f3d18f639341108f57037214dc8d2839c800b01ec72d8009000a001c0068e61031e05ac725400d890633a2002c12d1cba024403d8e5b083e04ac0378e53001a393c13f80b31b22087c074800902ce079c002818c82cf394c0068e4f04fe03a40968e5d012202cc6c8812b00f6396c20f821f02ee14dc05c8e5e800b04ac729800d1c9e09fc0598d91043e03a4030800700120d3410580050572462415e8e48825b01ec72d812d00f6396c29b83a1001a002403d8e5b00de352c7298e6302ce0a5c72b83590132107c0958e4f04fe03a40038c41187a437c1068e4908fe120c0ea863d006600d40b38e5700f6396c0958e5301d20034727827f041a39242418e610c5e06540598d91043e01840b487e9231105a600380090579059e03d8e5b083e01bc0598d911ca60034727821f0012337c72883bf193214dc1cf86fd1cb245e401e865903e62d7a095c07b1cb604ac73184151cba04b61df8c988257002403d8e5b00de103c729800d1c9e09fc07480b31b22087c09581690386395a095c07b1cb6120c3e98e6080f702cc6c887811ca60034727827f0166364410f80e90fde398a006c00d052239447318e5301d202cc6c8812b075601ec72681671caa0efc1e28e5b1cbe3964143812c82cf0a4472882951cae059c10786bb0cf1083e04780e901663644030859e82cf398c20c83bf1cb501ee01d822100f619843618696825700341488e511cc6394c0958e5b0a9a2f8464c835d1cba16042b78b611ca202cc6c88e4d04e60884172412b8256059c8588e5c82cf00341488e511cc604ac20c82951cae394c07480b31b2201840b382a31c99059e0e38cd2825702cc6c88e59075e04ac00682911ca2394c5b0869b1c9904ae0068e6308320a4472980e90166364429b8549041e0d2c72e839f1cb200f41a183af0256059a1cfce7719650d2e7318e51016636441e6856f0b0204ac4b083af1cb2334c726827305cb094c491412b816636441108e4d1caa334c72c82871cbd00360368e53016636440048d4b1cba04ac72d800d044246ca095c06d0012107c06d802b0a9a04aa006c06d00120f340068e61084248b406d8e511cc615bc2bf87e0801b02cc6c887810822024472980e9016636447318283001a157c89f853700763454726400d816636440038009032a064c72b8e49001a04d432c813700f90b5603780db00560ea215ec137026908de0418cbf2305060614191d08167394c15e8e63046e0f2c07781810106007c35e80b2857b0c2c0748e63079608dc72480ef03021f14730841b030a396c3bf801d00a2226c72c8afb0686393c1cf8537042908de1e580ef16b907ce1d98e5e8373196489b81b91cae031468a8e4d0cc21b0c10c86071ca106e60628d151c9a03740048213043206e41e38e5082e3087c07480070012323432d807c82d339240c8894e825b397c14180e907622d84727904b0fdd04161df8c9917c20d742bd40b987620ecc72d90bf1cb102ce0968e4e80bf144c29a400da26e0a5402f8e510ade003472d8e2d1c9a332c729405f882a08648b585370a9a02e472d400d852a0d1c8b59137082a15bc7298ccb1c9a34fc68a40078166396c8d28e631ca602cc72d805f1c9e14f40b48e61020a05c40038e490696412c0c2800c820b017c72780b31cb6001c724834b235e398c29e820d1cae0a4c7298e5120961bf435186fb1a222bec72e90b11cb1017e02f81051c9604240838cbc82e30084013800901ba05c20b4c1691c9e001c05984df020a392c084802d0cd608520b4ce531cc603a40038e49032602cc72d834b0a7a412c006410b8a7a398a006cc29001a0e7a082c00702be042c059923481730d1c1cf40b3800e39240c281f31c9e394c1a580e9016605a429b80b91b22087c0f38e51000e392408282b91cae398c1728237011a0cbc65d423781d20b94152800b1d4e1afa0f9c54d02d102e60b483a10172001c017801b057a020c06390df08b61232059c1f30166395a0f9c169020a001c72482b91c9e073c34f40b38166364420781690042002407781c399be1a7a05cc007242e3922059c007017233c405940b982d215347348e4e816702cc05c81690a6e001c724834b01e247ec86e92010ad5063672b8cdf1ca105a6017812b883e08da082c41f00360efc0828f471b21041672980e9005e0efc1d48537000e0d2c678810521ba497c2b54105800e39240788cf10255017e0168214800f398c72980071c9e040c082802d197a0852003d04b01d205a400380d90202392c046834b005e0634730841b00be36440e18e5b03e614dc1e183a883e7019407490c70d86079c728829303e5070e074853d0dea1abc726405f82d201940808e4b011a0d2c8e891cd218e44840e18e5b0a7a3ac402f41c382d20404725808d0696001c06c8105020600bc6208c3d02ee0eac2a54177838644fc29b803d02ed063674d806501d205a400381011c9602341a590c70d8644840c681f38cf2395a0c6c2931ca206fc02f81f282d304040c18e4a800f398c74d81011c96060c003818d1cb600bc0b48537046f0efc1d44169987e393c1a580270042002400380db01ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27fa3c0c7810bee45ec415882d21961c0c541870705fe0cec4ff91f70bd231142c4843d14951e061dc8a6f0e062a0c3838d7f150a17942fe8773201a265c3c0879389c22992381c703077206ac53747819e2a1e44542473589c2328a396c3c704f11cae1dc8a6f0942128c3818a8286ff045c1bf84748e3334cc24747078772133c537470390ce233237ec5b105811bd626c8c468dd713240b291408dab17e435dc45309111ade2eb8e9c8d63126c88846a38a1636521dcc9531afe10e4525843f147613541dc8a830ab6155453b8a7d0d3f1764285858921ae35aa1dcc69f0772141a34fc43f14760ee426b84d914b2292c532849b06ce1c3c38b877b222e29f46bc86b08cf3178464f43b994ca10e4525843f14761a8c52c83670d3e0ee4541870f0e2e1dec33c46b198d22a12351c5e10a0a13c42798a8908a62a14238836507722a0c21c8a4b14ca131c865869f0a0a175c26f80091ac6265c62d8a1502ca33247c4839921c20cc4514469f887e28ec21c8a4b0a0a0ee454185d709be126c52c84f108a617848658a65150a11c426383651ac6265c62d8a1502ca44f41cc90e1060e28a234dd02518890ee627786050be615541dc8a5909ae114c55690bd0d2f215424743b98ab629dc49e85611476299422484c506d61a5c4668075093a119c38a86ff07711a5e26f85f309e22a142aa8a7d0ab629dc2858c9b13fe28a465c87950e7a408c21c8a4a8d0f126c73a467998d213c4542433785fe0cda33ad0bb02a919ae10d8e708cb717e4247463d8a1e163c2a04267813a135435b82668c0f43143138ebd04f116ae2ec85db16f1168626d84708b37023c8f9409b8136278473345799842225a2b5cc5f06b5157e24780f9233514e60e78217052a0bc2276c24503b113ae14a821289630594925447f8a16408a22fc5f1193510a62298c7f08e2016c1c5802f06a21224247819f029e04d20bbcbf50afa0c0c0bb44238c1e0aa435043e78e9636521eecfe1075a3f7a1e3c1f1245207d21cfc6750b010e762668502873704fc0a08da6873344543ca86d10e4245f416f430b9e463c5c76b8dbf0e6a3c12002c41500090b96172830b12d5026e04d89e11e7609747a4434d813609546a4434b945e0dbc518430b92b60b941b3895e85cb20c44ad42d994ae044c46542bd882e14041cb871909510a8e0a786cd24e204d2150c305061a2cea11ac0e906620b6411a429187d622aa0b1c09102c50a1e030821f04fe4622132c1bf0d621e4a12dc7650b561492107d21108be3652106c5730daa0b72029c0530691082e02980a88413169c6224207892e31120f9c04f2261079e3078c44838f06846a841c389b63b620dcc583109d063e5308935131e319c531418d8c26189a0c0c5ab214505de11582dc82d3254c0b441718c4a4a020b4c5e514d1059e2d18d36825f00bc3e6412d82262942095c41d07fe0c4a085c4531e9902e62c685a08167163404e84d504c901ee1bc87ae802708b4935400f861243e2006c2430b01002e09b811d10c9002607d816a800f03a40c04005868a338a001c15505950006000830b1ca500060008e530166364410f80071c9d000600080b3000a002c72e91a51cb600347248d910012393c0018659232645e42208c990a6e21443c3400b882a398a001c0091c9e003472480b31b2204fc0028e530002469472d80dd00ee004c0018e59217e14dc4a1925e8013001406291b3001a39240598d91027e394c00280dd018a00247ab86590cc244dc361800b1ca2181c0078e568017198436186590dd6394c00280dd043214dc731825b054219e419782511cae464438386290aca166a003ce53000202cc6c89103000a031471691a51cb5000600580011c9e001c0598d91225e39e2003c00d1c9202cc6c8813f0172001a007c1bd078d001e00580011c9e001c00280dd01663644030810b2311001e003808f011a003a000c00d016636446788000801f392c6868e5080030e6400280dd1ca6003c19785390732001406e80b31b2201dc05c800100f5003e005800d1c92003c0c2807a81730034674407b9ca6003472480b300463642007c08f011a32ec728400b9ca602cc6c8800b0442087c05c8e4d038e393a005c00501ba02cc6c88061001a392472b8191001647448fe91ad00f6393c15c80c1001e04ba03dc0b31b2201ec085c03b1c9a071c00280c5230901ee0068e491cae06440598d9100c2001406e800b000e002432d9188802702cc6c8803d00f5002e72b800d1c920014062808f0002002c72880131c9a072405c807b0cb245e40608c7b1c9d030615c82068173001406280b31b22087c8c28e4e80f7001406e80b31b22001c004865b00ed004e0068e491cae02cc6c88221122a393c15c87ce801b02cc6c88e53001a393c10f80131cb611fc2438e5f00f6196400280dd018202fc0598d91000e310461e814b00fa3d5c03b80b91c9a00d41d2911280f7397c729800d1c9e09fc0598d91043e001406e810b00f602e4349814b0a6e4802085c0b31b22394c0068e4f02e21a4403dc72b0026396c2418e611cbe394c0598d91000a03740a581890a0206dc19783311cae464431487d309d5004e729800d1c9e09fc0598d91043e01ec32c916b22f204ac085820900260e6a095c0b3181d01ee0598d911ca60034727821f000a03740038009026a) (ReplayFast.packedGroup 6 0x141c42a848f077a0d5c27790bd0a96154c07e82b324b207544278272802b0bf409185fb002a13fc128826d061232e42f68ef50f2a1e5c39e86d10d9209bc154920d211a1ddc329827f037e050456d867b0d06476c38e8233095612b468081590ab62982137c609162e155421f855b0872284c5038a110d3e2822136c12305fa2a1417e812313da27dc4fa81650892132425d87290e4e1b643cd8a5884cb15443e242359b6e050c76841bd8296051c0a08daa8367024c13941a382ca299a0bec02f003e0482022c017004201a40224171845639da0b0d1b510c1048e17f8a2105fa28140b284c90c4a05840b88a2b12a628b43f484df02460e620b8cdb908a617cc302869710aa0ef41a8848d0aaa46d20b0c1611549058e5b0829682c30bf427884df05fe28b450289ef143e0c34510815989a6059422491092495048e18689ee822305942648398821f161435b404b89220d7c24740458242056200ac04505fa05c40b680151f1213fc17f80491f2a3e448db8281026e094408781111bc21dfc0a9804b0369044617f82cd04a2039c57f821f1ede3ddc2aa8b60821f0a0409b81870245005631280150a0d01264a98324802b05d400a8eb3008a012400a810f0221048e074829f0d8206da088c15b02ba04c47bd401589fe01142788175002a05cc09b818301ca04440918e6d15b646b434881b71d520bf417f8331064a3ae2091c045002a01c4278817502e604440aa843900a5044617e82ff029e0c940008f2304da09bc7878ef71e2e088411a4015808a05d40b98014821f1f642198d76802b04dc0878adb21ba005408881531b4e09b41378e0f037a37c2088c00104da09bc78781bd1ded005608780f700c6023400a8153022100566d3922104de213c7208df1002a38ca088c08d02be06d4910826f109e3cbc77b80151e51043e087814f02a6374a087ced702a236fa04fd0f51efd012602282fd05fe18941288a890fd236e4091884f0092215469140499b721fa4544812312a601240a98f911b722a243f489530092054c4278d208093213c22986250c46187c0ad809f021e012206fc0df12c9043e229806f090242fc1a8810f022a04dc19281630c7a446c0ea81751cda3ae475082651d2d027e0ad884f0246045422986251e723a040c280e1013e120485f835100de0444192816102c700a41594161822a04dc311861f0c7a1f3c8f541118c3e043a04fc45300931a5c166404589fe0bf41288afb008a21445448db9023203c407c80fb0092331479c8b272162084442784df1f3e3784740813f01ca00dc3c3817d030a19ec8d686670d22027c0db83ef14ee22ea024c04515123d6417f8048821f114c3f185470cb501265448851023203e407880271b721894311861f0a0e13cc8588211109e012424090bf01fe14443e2842b04f602340ba81831cda3b147648da7073610540728cd6809336e442784530d2e0b3c690404585fa094408e8aa509e613bc0b681b300d6120c0228eeb1e5a023403381b5244209b4137884f03063cbc7878ef71e2e3ca4208834704fa06f402480e902c20e52022c2fd02da0c2c09681651f3a019c17e830b025a0594407816d023a0bfc0da922104da09bc07680db04f63e7c7c48f831ede03a402281bd0222068c08781628223019c45e88c3034a04440b1412d825a23120d9c2fd15f618a417f8325154a13cc27781b286172d2445d41b385fa05b408e82ff036a024c910826d04de03b418580db04f615fc5a58eeb1e463b5c7998ef71e5e3c3c03181bd03652d2e0b98f391f3e3e247d0813920cd0c2e08e806900da361c1854b498226282a57dc2ff154a13c457d8a2c964f114c8608c9c95f706a44684aa58c4a141a549c309150b0c1c4f64a83a39e286253eca050eee27ba53bc3070c121e0c31a8a6f8d9e16a48e94a65860e296680a91d2813f038404f4a4b860a492a51dc5db06ce125464b817b1ac128a62698c50942b15a411949039206160c48240e381c603d24ffc5fb0ac527865a4858f169526c65158997836229c24afca6b036228924adc5830771253e05281188d2f17cc34b87669083483c420494995262a924a1c5c70b7e17342e982b68c7b045408b803288d3131423442a38bd618f2145c0f90545030614580c08fc717843f1493d85fa49a20fcc61503f124560478f6c919b136c8bf40b5a2e602d2455c0df2499226e2fb917a90a3114c936484f81da4a12230c58308c120c626391388997132c69d452b8b1214aa416c31b17e920ae17f827887e313141f847ef898a2eea3f4c4d70a0d1f860f881f5039208ba3e9c3bb124d1f3e02c9112895f054c6ba4195832a18bc25747cd852a085a3e2c35122e11ebe266836f092e3252148c5d7092e11243c28d8f0e4e0a4425c4793899634d4103478188521d9a395c6c905811c0e077808687731c0c51483b91e191c1e2f792108e071cac542870314ee156c54183b914de157451d84a10e0e1e4c682472b8e0629dc2a88a7d0ab62a0c4ff893d0bce17fc3b886c517ea0c0c18c921114291c0e38385d9077229bc381872b14761584541849714b218b452585890f02432c3c186cf17ea0c0c18c89ff14ca12c450a47818e061cac51d856115060ee4537849714b218b452585890bb21c1c6bf875b0ee6456c54247038e062a0c38390cb0f02265c80687730c02)) (q (ReplayFast.packedGroup 6 0xaa455e41778b562e145bc8b9b098e11240bb8b9907a20b6c5cb8d790f56137c55b84b918aa1c8a16dc4491736143c2f387ab156e108c6324177970a05dc2fa85191af2305c6a8923d09220c6c148c0311da905de5cb8b9b156e17a41548b790f5611242d5806b222e1dcc36886a10a1205da103c207170a2dd45c48589087601ac4a98b83092e1e4a103c2b90b5601ac26382070b120fac1488b7d16fe0f443c287270f662dec6bc84df0972169c68d429185b635e426f85890f3e35e426f84c700d62e941488577a31a2e4216dc5ab08920dbc2c484c700d61ed41e8850d0f3e35bc26f873b0e8218e438f87530bc642742bb82db0d291ed60359283173d0fae1038589098e0ae42d5806b07d62dfc30d86d90f662dec6bc8c171aa239dc26f83cd060608ac03485b305b91ece0358dac87d70fac6bc8d511cee068465a43eb840e16ac1f547ad8b8618ea1f5c36f0b12131c03587650e7e408c77c85a5174202c44a98b8e840f131c15c85ab00d62de45cd8b350892081c5cc858507a2216485584df1af22e5c2f3850f16a23212103cb9b0892131c3d58207172e35e460b8d5109be0f3418184b91b7a30e2103c4c70bce0fac10347ab9c8a1eaa1f5c449098e445c3b986d10e221c8438783eb0972137c31c85c30afa221455b420780d6081c3d5c95317190ae65868b1116122c1c1b785890572363a3b0d1230f3d13d61b784d11e6d0b1e629879e8573254c8d841598b8a109431c411b80d64a0a069c5d10af9033e0578d5900aa017a035c60900d628fa036cb7f23022e6a035c60d00d62e0c03681b1166101ae2fb806b0e4a13d4005860d10da01ac31d8321186501be28d923c80db17dc859806b8c1e281a034c60d215101161ba85a080230bbc0b6400b8016004440540219bf614f4718400b9006002c21f8840802f086c60a400b858e10fc06984df00d601a40108017008a002c09081548017002c181806d0f661eb43d581590f6901b601080170236371a005c021002e046c036806b00d20b446c3800b1d9e3bf415c8f1a808b033c010816b0bee0114037806b240a1d823ddcefb1b66087477847b98bc2135c62347b19b8a086c6e147af8b0a346a022c04510051e9e30691fe816316243d7404581620112068c5890a16404a022c80301a21f5402287a70f7a1ecc3fe84d70c5a36e47668d9b0f620d943dc87ba8ffb1f5402287a710821eca3d3c06b00d2056a022c7d50f4e117402242b985721eaa022c06b00891f5603580691b910cae5dd8fc081a31ff406880cf0ac24324195883d0aaa1f5418488788fab00440368873195e1f5241ec561107930a67098ee71c31303e7e08fa3177714f47e14b6d844238025aec24521c92d2e81884ab1889251e2f385e9128d250e149894296930aa44fc4b2da3ee2fd2591c04d0105218e5918862964f15bc8154b2382f605cc7374aff8c460cfa57dc71d1c212a964c68989092a2642542c2531d0929de00a827894b3022c0488e7e884b10941af49c987d200124d2c2fd05e111de8478476932f18f423a4965809e07d2214c5550851254602a81f48fbf18243078b2c846706fc14282328d7b060c0c28dc08a3b14741e1c2410af908de17e824304e906461e186bd0a9a00c411b80c5042503060c882b90fbe030242acb6d175e0dac5df48518bc22c8a407c3190f8b0bec17847878c02425c6d4475f993215fa0b0c161219d1c7624d849713751b8e0f0899a8d8318e407783cb11e51a5e304869e8d2334f4000467b811e09f48e846678cce2f0c2c689e68ccf162c2c489c88ca7142c6b545539e9a173c63e44998aa612648a58a528aa722fc4638495118512ae306860f14190a060b28a4a82470c143719266802b0bfc17e812307de005414082ff05fa048c1f7801502ca06c452f44298ac2156c21443ef94420594502412382460fbc00a82fd05fe12ac26f85530ca628842708f131459194e0d885528933128c24c8a308957048c1f7801505fa0bfc31284ab0aa7288c5078a6d13f224dc2a5ca4b1086499a255c5610ab610a44af81b11442286c50f849522b904260b7816d1e6a042401780d70752124a214c5f308a62ab434b876710aa10a41ba91e48867176479b4123802a048c17f89b08857042c6c243ef8246155417f8a2b002a265a16fc6d10e420b7c2d9875e877b0f3460b439b8bee0d448bd83a887330d448da430b963a2c4a091c01505fa0bfc0918a0f03622812091c0150246297c0b282ff14460c2c1cc8773221a27e21ccc6d1249627e2185c30513f1048e17f830b05fe06c41cc89ef061a048a1ccc2ff13de05942f48f5124950e560d88a1e861706c451042978032496a140c1b1141d09be2878d9482231384088412386062fd4516401584de048c140862512a6005414b8a8714ce05943bb86d90f3a478c65c429784de048c140862512a617a418285ff0ee61dc428386d1212a137c9258f6902ca29a2140c2fd0246254c00a826f1432285c18491bf154909be09182fd002a27b44a98a03060e2a9426f89f70222280207ec3cd0afd00562f9801501fa254450140fd802a048c17e82ff01fa0c1402489a514d225040b2924b0da61b249338555150103f600a82fd01fa13c450c426d8762089207ec0150be60bf431c8a18802b18948f182fd0c0a17cc31286230c3e00542298a891b72) (ReplayFast.packedGroup 6 0xc2e5868b07058f134c3fe86b684af062c0378b131676095c52582a18da61dd4150425782ca2e2a0c5c0f700de2afc55b8ab11eb6134c21c905d155d03de03780b10c0217a407b85fd0ee61dc436886c50f0e04dc3c88769058e0aa43bb926b1092490c160818b037e0a1412b830b0bd217f43b9806b1452079c8068a1521ce2b6a3c8cb3b03622e523c3c06f01620c9482440f78c0201bc05880f7026e1e1c63487730da220e43bb830b10d9095e634877d0dd21e443b4841b0ee601ac5bc8b3524ca0ccc2b481ad84ae06b42cd483980d62c3458392650ffb16243fe47878bd201bc5898b9d1702134c0f3858908722dca07bc5e901621e1c63487910ed21dcc3b8877d08361b4436286e910720aa43bb926b05860b0404680f7050a21b490981a90ce121b60b28b3090732bc40d488e48f0f2cec0d488f88c0301bc55f8ab715162a7455885e509a6079c0d885890c022ad2293c5830a4d180621c8aae86170aa43008cb10f0e217c3b9877d08361b44374926b23a6484c13e830a8ffb10e458247ad89c233b2185c0e910710ade0b284c90f061b3c3bb42a18bfe456c2f48abe8413134c2648b74816302c454e80b105422bc2058c30b060a2c7455f406f84121eb40378319221501be03782b7041217c43d681f10dae02c42f086110aaa114c3c2923310da030c497816d13e2281c519898902ca1ff47b28f6304064952037c2b7041217c43d686d7016201bc22fc63b06360c7421e86ea856f1eb436b82090be202c42f0861105fe117c2298785018a0adc2b6860784ea43544a8445f8c220bfc2aa85f108be178478981050c0e2ff4229919a90db0754126486b8bb21fda3d5c7ab1435046e08d863a858f21ac5784209947a02c43d68209063217846be84c105f63544163806b1a4a175c0358dad1571082651b88710b1626243d68a3710e2184405882ff10a221b4104487190e228ca439c4c11a4921c65038a370bae01ac0b284c913e21e0c367924b060635448208a3880df178430885f708a62fd431c925700dd210e42182dc90db05dc2b142c781621844428886d058e1424104486d816218444288b6b0b1a16144de8509173121ae0d88b0a908310e4411483d82ca2e1208dc11b00dd208e26484d516cd203e2678a3490171324584480389aa133c5b444f989f2036a3fec1e1146d032e065864c89270d5c1c5419d833a124a058c7ad01620c6488580b10f5a0c643eacd510ac51e1644d87848f9f18ec2e3880e8f7b488c24747ad8f5a286a3dac1e118ce0a6c3d9c7450d56422a3d6c9530f5706c451a476189ba3b6223bc7610771002e00584768f3f002c4cb479380161f3a31ec00b0c790e7e005839e8f0b002c59647238016352a375c00b15f10fde00583f68dbf002c630469580163c620fbc00b03ed195e00590f08c9b002c8fb435380160d4a323c00b0c8d16d60058d028563002c15845ab8016337a06dc00b01b500ce00580328aef002c84745238eaa1d22284c243189a01bc2e1863889eb044c45f43e38a364522193c3e312c10b1e2c58e8c841316242c18b6e83af082469640b19462281c05881d70b5628dc2aa8a3312a60c9c22482c714710c9e55a81ab10ce234a0ebca310162281c2aa8a33143611242d5806b146e05944f88a390a16075a163c50b0bde448c6c041d7855217bc2da8a4a816328c400581d701620b1c44d84f5092e21dc19344f58016254c44d8871064d12e68d88b10858f12e42d5806b058e2f2c27a8b85171226e42c587650eea180455944f5947a16ac25c8a07058e2f2c2248a3709ea17a44c4858b169513d6035899d0b164034375877309be445c29144b98162075c00587fb11360c9e21e8b2c8573002c3fd843b21c610f421683fd23ee1eb42bd41d7946216ac50382c705720c9c57d84b90b16075c32b8b8883af11242fb806b03ad0c9e5e58327166206c45c143278b5601ac22484f50a122ce44d68b330b1612cc375877309be0c9a284c5090b1606c44dd4509947a112403587650eea445c0d885088a4735e455c450980d62e3c88c86ea89eb2cd40d88b8c897339145c642b9858e281c0588a371466361400585ab0572160c1dc887f087612e421e83fd0afe15ec61d823d0b862be40d0863a8973160c1dc8015031910ee005887f0b6e16ec31d86390afa48ec0d08293231d093e12783eb852618ea193cd79222e2cda16dcc170ac50b1e21c80b0857311240358a3d24ca1bac3b984df222e35e451c4269845615f2103c4230a461c3a0ebc63909be1baa058c0b1145d05660058c3482370a4c30881d702b2495a058ca31016216ac51b8207023613d45c3411b86de16242688761023615545cf420789a205dc5038269040e28ca134c36f0b123be451c420788923c4c26f873b0e3e47e2037c57f00de15f2058c5ab01622d945b3844916d62c1403585631af2137c0bb8b6f0b061baa0bbc00b1af235440d085f50c22146460b8e7724de12440ac83e119be09a436f9279003e0c9c3119154816316ac15c820702ee158c2fa8d791aa20c6c14882c716ea2e2455985e9016246345c142c78016354418d8303098e0b1c5be886b15620aa444d8b2d104626dc17f80ed105645b413a42c785b617d41638abb0bd202c42bb42918a32305c937849105220f8216dcba50a1a11241b7806b1ade0b1c39d85e30c9a))) (q (q (ReplayFast.packedGroup 6 0x208e62c84c911f9180603d85e90c1611a425384a50c0221cc26b810b1b36259c4118d1a90e717a42ff87730c16175c08589c310e631645b4487390e6366a300c5e90c0217fc3b890950ee61cf423484a711d236e44a983651ade28dc53d8a8b1b52163c53a48e9957a11a2300c469094a288c2f485ff0ee61cf46dc83651ade289203dc5e90c1611a403d88ef120617fc3b988e91186160c30089978aba2322481c5e90bae17fc3b9873d18b223046dc810b15f523be03d8469132e23bc583860b1202133c692855d1205265e3058b050982136c6928585118101ee234807b0352127c50f407b95aa11a4253860b09ae01ec6cd810b1046265c692407b8bd217fc3b9873d0bae36e41b28d6f146e01ec4cf4ad588d2129424f8a5308d212943058abd15aa130426d8d250b0a291255ec4a50c162af426084db1f763492584c8c3160f125c4634b058bd217fc3b9873d118e128422988bf08e20df457dc3651ade232256ac4a5094e366c51a4abd894a17a42ff87730e7a114c23883651ade29aa0fdc1fb0f1911a61dc8469117206a423489ee957714443f148e9a4ca230a234cabb0bd217f43b985d715f62b5423481a918b210e446048bda1a20092234c46915aa17a42fe87730c1617ec169892d117a261c50d858700ea23a49328a1e91d32a246ba8e2488d32b542ef85e90bfa1dc436287730bf60b4c2eb8469157a06a462c88c109b2316c45d855124ce23a257ec4d918b52af60d488a488d317a42fe87730e2222f455e8a1f08d2288255ec01515792b568348ad495f7157455d4af99146085a565c203144d0e961d2856295772b2c55d81a911912aee56585e90bfa1dcc305858315f2499455d4af98bd217f43b9873d1ade0d946dc906895e3133c69b4acb8bf60b4c565811d117a287c0898f1e959717a42fe87730e7a2b2c00a8abd15ab22f40d58a22959f182c69b4acb944a2a6c560c92d03c2261a553cdb906ca35bc5534abd9a9e19e24d7c5870b0a26ba55dc1a91185267e62c8a4689f313ec27c490b8b0e16144cf424984920be22c9c587096508162878593040923a651381a91195202e48588e916a50666288880a815717ec05540cb8632032a0c0c5a3030100460cc801094b3023452c494385d6250a466c455119919ae13f866a90f7182c43d425b8bb2096a107c5ef041d2ae603091888d2b185434a47818be61e02143c0e7050d02e626a80b88c2f0bfc8de41b98c1606e20c0c6170301167e074859e871f131c1c74ab3a2a6495a547c21f151d1c7638e8e108997160c265452b89a214aa32bd0b90cad27362648a428e3b43f438e84a113992ac61b58ac0954f132456a4a9d8942129c4634a95a4ca2b321d0c3a10bf2114c2af8c8a9517135c4da49b99372125c25288d694fb13245d4494f93f2125c4fa445789a62ec203dc37909b6447c03d845508ae253c7a24a4b89f62bca40bc2ff102e15b250aca95154d26fe57e8edc937b0c8493849bb8bd241e24dcc8db093e2b2a1f7c3ef14f926de56f8497159d26d62fc83a108a6157c63f49ad805e11648cd49a7899e135456249a389a62cf24b4c4d5099e25a20cac41b032926864d389a10b06268a4d3c5870b162b92104c2fb0411267626984d51581265e2c28a2e92cf259c4da8585137d259e2c3858d16dd2586882926a92a303b413a490581da213c2d080a891cb18f463f488587a208b404e8e9e90f313542648ac28b5b177c37a41d783ae16b4233487785fa21c640b827090db31146e790da866b0cd4313485f888610c44d94859834213f2424c2190af920f62c283b8907316344c44817a00e09d2405c51502c11ff621e842d01b51fbe88080fe8f5716141e890348f2b055c0ad804d1e8d131626284d112cd1e4606180c709f91cb617f872c88e717842ea861d08e51e1e0b28858870710bc22080da86eb136c1c1847308e20dd431e438389b611542bb863d070611e23bbc27112a209d23b4d08707711b4e4e2875a8c03127c24d88be8973179426184e121850f6e4828c5911f50b7e0d080da84cf163413342c78c12449a15bc2fd2031095e26a8aae8467134c26a8b648413191c32b4111861a47bc270816505be1e5207bd1e30c6902ae07b89f1031602ac1048a07146e28cc18685d700d6059408882b70b12160c2c58b69227a26ec17f8850841303dc4f8818b01560824186825684132c3440584d70bc2175c74a806b201a1d6c4d3858305fe063458741fb86ca36e2055c18b13e202ac0fd8209061a08cc5bb811116e908ce24b8a34841318040fdcb0d160e0b1c25c40ab831627c42f48c690ee61dc436886c5140e0c341548cb10ed2217c160877724d6057c0b282090da602ac26984cf16ed02ae0df822b03f6049420d84df0bd201ac0f3900d0b12160c1198dd10d6a14dc1a783db0156326424546d38da220f43bb420998d21dcc368926b0eee059415487710d8a17a418682c119621da420d885f032613fc51b85e900d608240f3900d0b0608cc27487310d690c2e3f78173102d0a8617f818c840f112410340f781ee062c3d5806f0162095e26b91bf0a0d062e0378a3e81ef01bc05880f70316095c18591b1165e06c4150924b02ca2e0a185c30b0c03180421c86d316ca16248b746d38872134c35b85890f0e1ddc369877522191e1e0b28b668c0301bc41e82a10eed) (ReplayFast.packedGroup 6 0x18c24f0c3691599273620c8396921b24344e68bd493bb2b4c57a830706122a324e6c36706d62f0a486c36906d62eca0d5c1ab03522d52475c90d036223aa4e2c5d91f15270e8e2922705e526fe71783af20c50f7e1ef858086b70d6c24749b9979a0d9c5dc49b586d20dac5d5446188c23552485c5330ac51976485848c8653060c0c2832921a61972474c8e91dd126be409897e934f0d4486f49a38c8e46ea4cfc7db1dd20ebc4bace7b1dca0002489cc9918e91f8e30985190fc522de6d7821b1b6122be45789d1093a22da485c0d715d9240e017838c920341d447ec08922e644d480348ef8a2e14d2474c863043a26fa471c1cf2439237e26d840c8f2b135c87041e983d21e5246ecdfd075a37ea40fcab1158d1f2646e87c9103e37c246ecfe516da3eaa46dc05b0719236613f807691af0ff48f048d5880e0e1a469c0e122c91bae18d86ea88c3234c10f846091a7403c593902c90eb21d4700407781ce087c152923700ed21e60f08dea90eb3ff41d79000836f03940db482387660ec460582211f8d204e4b683d112e91e563ca904c8f6f03648f847959c4a0ebc82845258bb61dac3a0836b0a4a16bc6964571a12617fa005c7b71bca0e0426d91d51e8a0154005857110a51b4e62c8a7c8b5b13544e64567899229a2234c4d3099229421f9c4d314b90ba61108ab880f70ee42b382e900f60fcc21c899c87e7159c21c807b0ace11a42d642e980f60ba42b3810b10f216b4469890a85d30ba430c85670c1601ec1f9895315ce456c3b9873d154e2a521f9c567087201ec2b382e9133a254c6dc836507e50ba603d856708720ba22d6c6b70b590ba617485d70e161dcc8ad85ad92a6280a2b3c07b13f201ec0d889ee88d316144f942e98b061614563407b80f60ee212dc5ff0ee61dd439e825a840f1c4410342578c1e349203dc25700f6159c08586d308d210e417485e90bfe1dc43628551036226a44ee926712390ba62f485ff0ee61b44305858705d22c64692446980f6095c2f485ff0ee6159c36987950b5a1dc484a86d10c1606c49328439141e11a453945ad802a16b42a885e90bfe1dc436281b1141e29b493389368f2b042c0d890088da7159c03d82570da610e408585e90c162f2c68d85870f1b06c44c846d380f6159c30a85df0bd2095c2ff8771212a005484f86d30f1a29cc7558da88f1b177c30a8015213e17dc4de872510361ff2369c1b104ad09de04b809304ed159e03d84390ace01ea234c4692119159e2f4860b0da62f2c2b38d1a8da717a43f883650f1a257a2b3c58312bd11a62b48da88743204c2b4926a84af01ec21c825700f6042c30585e9145211a451685ff1a361dcc3b88721212a0e842b385510da5159e2b38a231e4228821d0cb45168e0e844734469821617ec2f4855108d21b4c2fe855d165d1b4e3bc874d144e09bc49644698bee28a431c84df143e182c2f485ff1a361dcc2b38721155228821d0cb4f0aa2278203dc07b08d2182c2f485d7104617fc3b98771212a1b4c43a89530742134c2a887948743182c1d048758bd217fc3b8909512a61fa426f8cb9204a465c69246d38bd217fc3b9860b0bae1b4c46c89e4904701ec4d7860b11aa34923cacc59176a3f5c5d745938a1e163c6ca407b91ae17a441185ff0ee2425403d84690c1617ec16688d311b6134c2c98d2512a6157452783091b5215a42b3858f2136405c82a90470f2a154424d829310ea217a46dc5e90bfe1dcc2eb8c591481236639e8db906ca35bc4cf48d78c16235c4f288d90b263fd469248d98c16244c69248d788d2234e6dc907511a5208e46b89a30c1617a44118d1a91af11a46dc825706ee0f9446948d589aa2872469c4d70093178400a867918b6012404444698c162eb46928585148a182c2348bad1a4a161425088d30aba28ba469c60b0bd217fc3b98bad1a4a160c2eb899e90e70d94423446990e611a4458c1b11489164e305859290e72cfc30585e9188a208e2c28a1c8c03189490345938b0a134469244698bd217fc3b985d718b111867118e270ade381a1d0d0251a49043e17e8fad021e18f217bc2fd021d095e2f485ff0ee6182c2eb8a250b061d6c2648a20847f182c2c9410f855e08fc87282f7001101ee1dc846900f6043c12b83a111ba235c24d855d11a50e86087807b08d2095c46b89b912a61184471425780f6043c305846904ae042c46a858509aa346c35b85e711c6237c4a98a9d11a60df41d0425780f6043c23488dd04ae179c2f288df11c6254c54e88db11a6133c1d083db86ca10ca12bc5830c16346c26488d8821f01ec234849f021e06a454f410f88d21294253807b07b6042c30084d712a6366c55f8257021e2aba300c10b0c162ad44d38ac506fa16141d08d1b0bce2b7a1edc469094a129c03d83db1b72254c1b28601156e2a5c55f46019b720d944a985d70c5a2a2c87585ff0f1a1dcc62c8ac687b7182c56e8ab507b6160c26084331a360d942f383a115bd0fce3c685e514050f6e56e8ab50b0626d455683f315bd01ee30585d70bd201ec30088230bfe1dcc45685871a36134c2c3860b07b612cc21c8900904706a4234849f143e180603d85e90c16175c30088730bfe1dcc08588b110463492458c5870b0a22c2439c60100f617a42ff87730e7a114c4398afb0b4121ce2f4860b138a34942ff87730bae)) (q (ReplayFast.packedGroup 6 0x8ac8ad87730da200d43d1826313e649ac5044263a2b61dcc2eb858904c61a1c21f80aa83fb00d40fe8a468dc7184c3ca41fd87f200d449c89fb22de00d42c283b903fa1a0e3d18a10884b060454e8d1a87f300d421283f912821b8c0c08a4f1336272c2eb84d521ae32ac6a08e1b15010fe621283f922b61dcc30485ad20190fe64c5858907f1109601a8a7b006a264c2f28609084a2c0c68d46759bd20ebc7e046018936359a276cbad0d6d10962c68a4687f31adc26a898a8713162c2c4898a86a726d44dc42c5922e277a151c6b714f5092e229879e825b11ac387812c848310942bd41e78ab22b4c6f641c5905a092a067c2a905c5027e28984ec806b033c01a89f5038a027a0ebc2031d05071601a8551019e2bd42fd8a5714820714415855d1b0a29440f383b912a616141e88f2b14b907160678035148227942a890ff131a1634570870d0771027e04f80cf006a279452083b90b0a090204fc551019e00d41c4821515ea017c1e78d591266295c5208601131900d601a809f09363f1204fc03513e6027c1dc8585019e2674120409f8aa200d44fe85e713e6033c4ce8af500be15741b283cf13e2260c24d858d0bfa1dcc38483f8806b15440678389042a2bd42fd85e903ae17fc3b987790ee21dec388874d0e6e027c4238035204a1c2c1dc40358d8a27942a88389042a017c289855d06ca43d41e7846b08ce1c3c57d88730b5e16cc225844d04063654162857b243a0d4c115803500a2071409b813b05a237da0e2c6c50582490434187310f1e0a8c4c5880715ee07740e242a38b1a0e744c8409f8bd2075c2ff87710d8a1dcc38880cf13ca154457a82a300be15741b2809f079e2bec41c849b08d6119c2d9887304060b1409281130ce921ce4ca858d149119d6439858d0cea2302439c675251920e641c8a2e8547075c2a880cf0712085457a902507720a8c385c82b0b0a1f643e4893083af033c4f285e90e16211c2fe87730e2221cc02f836503ad21ce067870b108e279412048478bf615746c2470b95c21c2a401c6b7147d1c2e2f482a30bfa1dcc388855d0e1624c4497836716091c2e4a98af5019e27941c482a30aa20854385882b0fb21f22385c9591b9e293c4cd8a810c0302741018e9685470ee42a8849b0aba24bc51c820312a628fc8ad909305450f3e427882a84c7224450540cf8aba033a120cacf0771079e2898a9e819f079c57a80cf079e09044fc89f10942098a120c3cf03ce2bd406782ff0bf617a42ff87730eaa1804587855110561fec2b68b0d1aee08ac0e78b011616080c168866f100a09041dc86898b0a0f4468b42418a26017c12087c306ee11bc7a0460183ce2bd40678263905615b46bb81cf0f91079e1e78969019e2bd42ef8db5126e24a42f490c309be15b47818935002212e44a08f9b08a618042fb824e819f0f3c0f380cf0aa2098c586460180be470c63a42638bce2eb42eb8fa71a361dd403584a10c01079e06783cf10060f3c5d680cf03ce175c30187730ef21bfc131870b0771180652287a714bd033e1e780cf0c021634587426380be238c43940cf8c061de437f81e7204a017c47180cf06ca098c423898884c715442c68a4913e6080c7d582631d2d18064c484a11321079e57a83cf0aa2251c4b4893715f624bc25086b703ce2504771892a879f157426b8af50c020bfc40286130b923dd429a808904e244d41498c1d079d18062ef84d715ea35f43008ae10dae2a240868117022a1b7c29a836512a640942d686b71432293c4cd8a6902ca1a22300cdb915ea17ec16886011ab2254c57090250b5a1adc4688941147e266c253888c8c0347b46ba8601067d2c466e68d1a961f29142508a2e961b28e42508a6c9617297c2508a32874f059417040df874e037a583c45b0bee469c7af480380d6200c69b44ed855e13b2582c70f12692bee498858d12212bd603d8ae195c2017a573c25d1d8513b647184ec95c342c463a4adf89361c3a48bc5890b16245a0fec30d22b61dc436287730da21e2c3df841b0bca159442b82a924d60b0411581fd1cee37442c68bbe93bf247c2c6896a93b7277c2c189da95bb024c3e48fb30f8d2b5621f8562921324241e888fe8dbb1b7479a848c92db25b404e892495a715646fe821b1c292b1e1c18562958b1d6c3639266936f26dc69b4abf9f622fba1c7c165071d2af62f782031952319a127c61103aa093a55bc31b1aa126de4db8d1a956b03141498871081609d2558c21b05812abe26a84c9176d2aa60f089c481a30dbc0684aa797ea0c6c18e838295472fa40d88b5a911b1f240e78fb283a708540e781d30af921f64168d068c972f3c1b78bbc87d70fac325406d921a01b20b6c0d702d914ee2ec853a90b70a545fa464b8c9618ea04ac89f10b61fcc43e8095111913ae275863a953f48842bd49738afa15fc28d83e08c97192c31c46d392e63d1222bc4570bce381222bc5d7188a17f422b84d30da61dca4f4c6911ddd272e4e589e8953b16944e249b78bce17a44db411b823618e2548c5890c350c161828a91154527a65e2858d13d12a5e2ec9282952b2e945b883d117112a3604d813b18c52a2e26d818c937f2a3454589be951b416c71483b120bd2a2e1d983ad1c5529f622c8e2094532f6c5ec858f17b90c165928b57060a2b82395c5ed0c661cac3cb46318c12) (q (ReplayFast.packedGroup 6 0x64015838d23d1096e31d863903421ff2104cf8f077106ce04b81b2815717142e780aa80a301441c641fb9612127c2528a5283171a1c6bd418180623c1a0b3c1f103f902ae1f5857c814b162c55440a3814601ec2fd8521014a02ac43f816705fa185c90c8321063e2b1a0b3c181014601ec05580a50876034e00a8bf51496063455a83228157029405185210c0202ac03d824305fa1a0c03d40ab9b9a17fc3b986d1015606c452f830513f212c450740ab87de28b2052c181014601ec2fd8521014a02ac28d83011ee6354406987e28157060421a818b014a17ec290806f01561c7430187730e2226341fc898e81572f2c2fd858b015636140b3418b92a60292055c58b0bfe11a43b9900d04b618341b58a50814b373405580a5133502ae0518dcd0c0217fc3b980ab0c1240c480640ab8f1a261a052c5ff0ee6159c423900c814707ec05280a30b06182c05581810a4208242f4862d13f2062c2508af08413028c0fd85830c16081e8188d1a83f7254c05281fb0145029630080a30b06182c5e58d25129e2bc44fc40a38772028c2f084ab0302136c15040a389560ee40c080ab0ff60ae41f98dcd1406297421c8a73092e17fc3b98711040e2864121823707be028c53480a507f208242178a3e840f1764448820714d112ae0c083b90c0212ac259c5f70e1512ae0558a731b9a266c42384cf0b16346a1dac43d0f0909a6255875a8157456c3b9873d01562a6c0ed858304d20bfc0c085d9105610e405283b510a2172c48243b5a2b61dcc30487f6815702ac1dc42698156060430085190a420ed425982690d6e160c4d089db13ae0c347854519a05e14648ad87730c1217643fb45198a421da2259d15b0ee61b4430485d90b1612cc1dc801313f10ed68ad87730c1217641da89ab1352160c25943b5a2b61dcc30485d90b1612cc507430b9f32357a134c4c9099e274a055c6010302184c18585191cee305c21e8557039e22c417f921910a2235c31385b70a9e0e4429080ab22b61de437f85fb0b46361413483b506d6282a458c30b0a3206042ab860122b61dcc3888609206240344c48983131e0fe4134898d205e26123fbcbcb0eb50c2e185860103020bfc30988510b461fdc48b84b91162294a48bc5fb086a3612458d15b0ee61c441fc84b9086a28d23fbc52114c624d442b8a0d0f2b090c341c51d0eed168e4a789f9097227da185c60122b61dcc30485d9061640c43ad430b8b1618048ad87730e421c440c089831322168c817898d092e0c2c4c7460188720602134d15b0ee61b44134926a8b472654488885713090606290818087f30dac56f4389805e05aa140c6090c1a25da0c0c2810d0606042d142818d06060450e807b13e617a42d285ff0ee61b441408e7704564234504921903e10a064f985e90bfe1dcc39e85a503b629243ca850b071214a421f87730da228bc1b58a412316135c62d828083031a0c1fc8bad0b4a076c0c089f30bd217fc3b9900d13160bfc39e8a9b07721b447ed823704ea282411582a91e2a0b721fcc9170fee1a0c2d283f90ee6155c4588a2f13ca180452049178fee1e521fcc5fb22b6293c1fc81f08fef1a0c4f985e90b4a076c2fd858307120ee43fb8a491cee48641fc822b1412293c4b085fe8fef3e9c285858307720e242938a410ee61cf43fb85288f2b16940ed90890f2a1092458c1f10a4e0bfc26b86790b962404238468389aa16242d281db0849169634180350b4a291a2c0c3cd04561602446c20314e91a0e34181fd00f51a0e2d281fd006a257c4a98683006a169458182a28d0722342c685a5006a27ec4c985e9002a17fc3b986d124121a0a446c1fd006a16945124877802a0c023fbc43f22b11b8e04e8d5a8b4b16b43fb85a503fa01ec4f985e90bfe1dcc43b87a313160e2437148778da207f414047f789aa16242d2825b06d210940f086b703fa01ec01a85fb059a062c3fb8d250c1e155c0e98cf5040621dc4ca47f783fa01ec01a92510f4627b43078d1b0aae26ea2d2c93109aa16244948d250c1a24d22d1c8b11439096e2eb825b0b4a168c3fb48778f46284a140ca1d13e628241408a42907b20f452348738c1e2712423c60d14d11f561b48b7a8f57319c456479589aa29223c7c50b157917be2ee8a7c840b17bc102451b8bc22a2a1efc51b07bd011622a80448ef7182c3d5473789a228ea386c0c310ed065614781948e1721fc22f40d385d6034a343c3af1ad9185e121893d19a1095e2f090a683fb07f412b882b0ff603b43c243f98ff6110c218843f0c9a1f5212bc1fd006a0fe47718bad0c2e0b1449582571251185e1fc81fd175a185c77183890d0e1b8e0f084248d0f260c2f48d1b084a183c0f089848c2f0fe40fe8ee3006a31cc4c98a4713f628442c6825687f3254c0fe40fd845603f20fec1fd006a29ec52783f909aa162430b8a190f4635fc2c484d51621185e3078b1083f737340fd45278bc21b8a131caa108e907f61fc81fd04c6185c1dc915b0ee61d5439e877905fe15b4293822b0b1e30bc3438a451486292425c8557161d1a1e8cc83d11466155c53146178f46098c5d6905d13e6291452181111411098e17f856d10561f6413185e10dc619e41dc91750cfa19b43378583043645bc4984263905615b417f8263088602a400e833b0c2e0a4c18b85b585d616d2131c9e50ada) (ReplayFast.packedGroup 6 0x3fb409c8fe900820eac1df83cb1fde3fac6fb803d24561bec331891a84230fa41f687d91d1d04e61e28041808218146c28fee824f2c8c6fb40818776158a022c8ab1ef63a3a021c52f01fd010614f8041008a3fa40408fed068a010c49388f31fe23fac22e807f1fde0eb415e4043808a02047f683ab1fd20d1422e807f155a2a84747804307da0dc437686f122d6198c91588ab1fd60f046fb40819fde010414f841d088a01141af849108e22a847478feb07563fa403f83cb1bee3fcc45584190cb245ac7444045878a010414f87d31fd63fbc02d807f22a2228c3918fed06923a3c09c80831bed010614f8cf319ee0fa402280411fd6107c3f8840906f2016c23683811d1e437c42880151642020c7d1807f1bee3f74580825d01bd01063f88fef00fe10241fd8e8f1fda01041ac814d042101061fd8fed082210240938e8f07020de40338fef07d2117414f8f43068e01041d880811bed01067a1818501c201fc14f811502b61bcc7d18fdd0082194412e86690cca03d48d6859f04fa2b6c7f383411fb10d1e1a3807f00de0af49158ff10dee108427e90dd033610de56d8f7086b337dc09cc3b1068e104444188aa80ff04dc14f83591bee01fc7a1813912423bf203fc3591bee0a7c7f7814700fe3bf2004c17b00123bf21ddc53316010d660a58fee868334347b8400982ea00247b8429f9fe63fbc1a08fe91fba0a0c0778df700c203b47478037011603741d9891b0cb20a7c7f8841b03121ce214fc0ef01da3a3c1a08fe91bee00dc1d9891b053e05d47b8429f8cb23f7414180ef1bee01840768e8f0116037414f8739030a488c7a1429f81ba03bc0768e8f053e031c05f8cf319ee106420a8feb1fda0d64248843702f6326486f8efd08f6151c07f8792853f19843618c8d1fba0a0c6fb806116023e8c0bd825d1dfa05d414f8f71034a03ec6878cc108363fc21a0cfdd050603bc6fb806101da3a3c01b808b01ba33cc67b83bb1fd610647f783b112361964330916b0e721b0c0c48183030a3fc47b88f4306823e8c12e81a516020a7a1a0c10101de2fcc08080bf090a11f41cb83410f2512060bd8efc87770eec063835121be3f7414180ef1bee03b47478037011633cc67b8fef029613d42418f43090210547f683fb247912060c2835101ba02fc55c8671160203c4240856689eb03b474780c302ea1b747b84323864616aa1eac4f5146104ee09d80de861f02d404440e38c3a184c30a83e904a21804706861f03d614cc13591bb081a0c3c1e690ed0d5e1b6c8e4867f249e19f41ea86ad0832010c0c180e28c3f187c2e48535081209e2300c61f04e2187c13a8251229e1abc044924f0ce619f4347818301d21ab4320856f082a1804337447989ae11e2458c4490995229e2d387ac902f06348ef86268fbb18543fe89d5047609d239ac4c30e691a767cc8f20807f182401f40bd89be104c05e454f8ab601ba058c5d70aba1544058896723b90b7e21082de86232a34000c00113d107e600e925c837f023c453419583fa26ba095c01f0062185430986111e8e0654337812b01121a3c1929135237619cc0fc81bf030244ac12886730d5a1f7429986b50cfe0d3c4e48816825719bc30f85c90b8218443098615079a43b436d812b016a1ab42a783110a7a0cec50a41958c22184c8ba8215230e461433985370622022433e841d01aa023c1e6909b23ea1ab436d843900ce13f40ca869c8ec706842d542c18bda0b048d5876290f70c34383420d861a0832434c2fb048615b43bb81cd189908de6f38fb907623ef20b6cd971b3a086c6cc40b18bfe456c2f38ba2804b05b411b855b10f6009419b807b02da2fd42ae855119320cdc12885330aba1abc15b886903d202c2012c16d0a662fd42a8855d1932156c01280c707c20c4c1b0825110f60cdc35782b7153221a68218fe7208a3874813803d04fe0ebc10f886890f73c0c166402582da009411bd12b238100960b680250ab63c0c166855d17ea156c803841d088a2f0411b8a99101105b67ba90b100bd00962ae855119323cd40128f7500be385c24540258a6221ec0b6802f02de310c660802482db0f941f08c4d02d921ee8958c211e020f82437c1ed03d600ca17cc2b105f1215635790bb0a69214e5d08ba70b1e2e92423c5d50a622ff2335c1bb0cd6086c94347f7958228923f1c05704f11dee29e8a8e87af18bc71b400d98f2174400642e3879a0b8c11583d6898f131c3bd4481890211ec86a47d597ce334a191c0c501860c8a3c6c7730e420c2a3b4cbff183906f60a4886f02863b2a0a2c1bd02891c767079021075e4072341c8230d060eb47094235955608d40a4813d1b951c2e0e782728dff006c48146918bb2176c4b746878f8209e2341cad31f7119d63e6910a8c9f3abc6cf83af1d59185e33a8fbe882f3fac20b8ff08c030194142426793820a6c1334285837e0a142cd45cb92ea06d41d687da8aef145c0f585348ae7173c3e1857683ab43540ea438f94ce26645268a170772455c1c745238a4615ca2d1c50f10f5159e02e80328a33137c24544b1926a07844c7400180021a4412e8f088957458445644a5825e2332234c36b148110ee2ec84d101a10fe6327838b08e90fce30489c487df015442943eb8a4221541b787d483ab075413843df90a6237a182c43307710ae607781fe8543))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc5e080b5006a14cc7ed814b008238e471d8e311b46032c1f6849b11f5010607280bd20fa41fc83d903920da3b040c4841b05060ecc01e808b008102f606581e9181602f424583b31e6a217473d8f24817b0244072806120de3b0c8409083007a0fb40c480bd05062ae407a829b11a5052e0b1814b094e3b0c0ba813f1f3a3cd47b0414b82960244030827d20de3b0c8409083207600f41a283ed031202f41b9800684fb127c8ce8b7507a22d920b1ce391c7638c46d184a7093e0fb45b240b5816a058c71c8e3b1c7e2a5424e89531451058e0a58a9500ea26ba0a5c14b20f502d648388f711fe02d445483671c7240e4110906d0a663f3a065c8f111ea0f4447640c9815a1fa205ac909121d02c635780ad10aa170c2a8855d068e173c24440ad819213c405681630a0a009421c84df016a156c06580ad0bbe35f41c740ad88720094065855109e235fc2ad80b5088602b413e82f903b614cc6dc80b1087e156c1b882cd1aad0be605a80cb087200948a185510ab610fc13e8035068e0b34713905320ae416418a83b1064e293213ec443087202b43d281e50efe21544308151009a033679a87ec8197110c27784f30872177c2828358819310e401291430bbe006404980bf0aba020c0648015061e4312064c4390ab6006401481ef006a20d205ac0b5019a032405f8019005210e401285df0ab613c42a8850501960d640f7803481972274450858f113d02d621c80252286177c22185510862141417c8d7d016a09f41af8035238e032c0b1c4f30bbe15742218431087200948a18505016a154413e8371006a14cc35783791afa471c0b143799842141426f8303066a36e42bc815d17e637243df81e911f102d62ef85c9011221540d080b506b22562065c4f70196058e0b1815886bf1544282855b14fe0094400832b8772163c54342f98a0a20042ad8551004a01ec53f82cd0a0a10c4221855d0872177c42984f302b20d641b8832b052a086410a8817003a00b4018887702d60be2195c0ad000a14f48148eaf06be25b40ff821b06550dc61a3912b17c10d7e0f48eaf010225b21acc015102e16ac438426786c24342119c025178102c62ae8267046602c21a3cbe1217e0d1a108ceb5042229fa1a7c50f0b0a148c29f434786ba14d21a0c5150a6908465268a870422299a18ad02d1f860884713402588720092133c26712c50b9e26a858d0ec9099e0358b7113822ce404e829b18ae099a012c5130aa221242188443243a31d4082802513d616aa171c5df1f010b3e9288928857b0f240d887f685772d8c0d88bea853f044c4fa428f85a2055a13ec5df21c105ce0bd817305c60b9a132c2fb04760c5417a422d88921e32108c4c7077108362b281bf0412005425541bf899e10e4463419f9186231445888c682b7056c46780a3119215440cf88cb117222941688203000a1f3419e419f82b6233c05188c90aa2232c45c82cf00f6238c0ab88a482b722e43d485551196229433a8203000a0b2c885843d085a19320abc203000904e655688c28253156c46441218bce15c42a0410189b23b62070c1f30d0d01fe1d990bf1f6d011e6eb8f63043e3d9a022c2170bea1c12004c587045a0aa41064005827204847f6819f1fd2001420981890122002477e8fef020237dc0b98f71008e3cd4022404782423fb4048819f1fd200142098189027204046fb80091dfa11941a2807f07560f0415e8fea800b04847f68005082a3fca022c0091dfa055c735815a800b00147f9404180c20112002c005008101168a2891a800b00144278fe8800b00140318f4300123bf40b98f351ee100160908fed01223fbc0028fe7030e0a3c0808df700123bf4022815b075635da022c1211fda02447f780051fce061c14781011bee011c0708044808f04847f68091030e0a3c0808df7068a002477e8465008e4744377821106e1040603083b301ca451409440059fde3fc4004829f034210842d58fd9033e3fa40028df702ba01841d980e5025232347f981bf030606147b88f43020225c2002cff3033e3fc40d0829f084216ac0908fed1fb215bc7f480091dfa3f743578fa3199605ec35a8e8f069e00141f487d8833f002477e884f02b705ec747404180823a3a090c04124423a3a022cb2b1d1d01062408009824201040ad8db900123d0c07c81211fd23fbc3eb8df7076601120adc0091e8604847f48fef008213fc03f865f0e3636e43eb8df7076612b409080091e8601046dc80f9112e049e21c85a4801304847f48fef053e00241d583b3024d011603f804480133fbc09280091fd604847f4804109fe01fc14f819f1bee056c094865f0e3612a422e811c833f013415d4129807a246a004c041001204846dc4009801210e40204009853e082c747839100123d0c094841702ea49ec7b840099fde04847f483ad00fe1f5c6fb88ab0cb245ac9188ff1033e0022094cfef02423fa41d6804109fe01fc09486f721ba1c6c56d84ad1ee2169407dc0fb112d04861328feb1fde42ec6fb83b1217637dc4278e8f00b601fc45586590cbe464c38d827d08ba048407c80fb086e3d0a13ecfef008213fc03f84a884cb010421c90bf00b6099209ccff305063f72020c27d053e01041ff820a808304e46fb83cb008104e674781391fd201041df8feb06860eac03f88ab0cb245ac4e68ff284fb) (ReplayFast.packedGroup 6 0x182c09640b394e6182407a8a6d0bce26440598a6b0b16081a059c0f5132202cc0658129017104b62c382068253288c5398a6d00be076c49b829b0d5203ee10189f8819729cc07a8a6d126e032c507885713f1032e05980b90a26157407a805f1226212449b8a3503b6184c2ef85fb14e629b42f3899105f635f44fc80cb0982080c42885ff0d6e1aa452f8a531b0a1dcc3bc826108921c448eb8467044a0ebc32240f58aa203960518a6a8173264481880e48167264453985fb01660ee42c380b906f60e045e58d851b9d03961dc85870d6e29ca05cc99101660ee42c384ed14e502ce1b2899114e618242eb85130172291401a81db016502e61b28a730bca17ec1bd83811b0a31ac89d40b38166160405c40cb948a264453985e50c12175c65382e68193048c50740bd8a26007c1c287c3243a017c683857b01b20f82058cc5f07c502b663e8034801b00340ad88c1015a232405888cf0aaa158446580bd117d02b62a888cb0ab6233c01a8b61015902de1658675000902b6452828f1171003646880b71186032400688c9004a231c07280ad119e04b42f285fd0a2608b446240ad8252003605888cf0872003405640c9816e234446080f50ab6032c06488ca81eb02dc46188c109a243a44688609119e02c44648025118e07ec07a88bf06ce358c09c88ad077242443b986d10e121c44621846b08ce22ec2d98172816f03ec46080f5016d03ee4688163119e03d407d40b787d202dc463802509ae23240588781119d02de46880e5117e0fa405b88c90296156c467414b8bca31c40a540fb8162232445f80fb004a231c25c88c482970e7427088c48273233c05888c9004a230c46386090aca04b446085850e6d02b62b083b90ab602b4464412d918e0ee409688c902b6234407288cf0bca17f43b890950aa2232c2c788e7118904b60ad88d101ea0394058820d119e02b422985a1038647b434c40ad833e22fa006c0b1119e02b446380e501ea22fc30481390982136c46288c309c20dac0969107114a3c7438a815f02ca0f343a088bb001a1eaa09cc50b0162233c2ee818d002a22b42c581bf10d614941b2813881cb03d445f80fb119e156c464814b093203940b1c4db0851052e21c80f5117e03ec46785551196156c46080c909ae1e0207dc0b10942232401288c681eb158446780b1132d039646380b7918213342908609016e032e46480b10aaa233a064c8c90162233c2b088bf1186134434b40b18bf602c205ec5890ca61cfc2ec87a7118902de34f88ca8163028c46740ad8aaa232a03cc56f077100de0e7912f04e1009601283b9087201e401b80c90aa215740128953015a182c058860b006a076c43685850c061dcc3bc871123ae02da058c61908ad02b621c8079006a02b40128431088602c42838625019602f4770807a819700a400c884503dd02f6323807a816302b42838625087201e401a8fdb0886254c01b8391019202c42ae8025017a032c0f591bb10e1032e26080350a6630842bc816f133e259c40140bd815a141c2608953087201e401a8533006e03242a880b10aba182c05e87af072228bc24d83ad076226fc5da83d71c6902f62eb85a70bca179c5e381690f0e2ca205bc931148629044f9870f1492080c51783af044901e6012855b0aa2032403c84390c52084205ac58f0b2648e46d4407992a641aa03bc5eb0083163c1a74037806e15742a88c990192156c05880ad087200942ef844308620d1c5f08531006200bc00f845901520c3c0208077112e055479a8133090e0b542ea8371059a09941594077912e0572020c50719320c3c22c8df5008217541688b61090e34a4432800500f6238453f8203115101066fa88b505a2033201bc0ad0872009401b840f062601da01bc55b0aa200dc2ae80ad087200945e080b5008240e454a89af00f208642ac8533181501e681f903d202215bc5f284b5016e3e12020c0b5004a2f0401b85510ab602b421c804120fa26bc110821f1fa62d848014041816a01840588079004a2f0406484390ab600dc2a88a7f008204dc2ae80ad09fe062405e907f050603947ff821f0fca032c4bf40e580c2086480f89150cf61a4c64681b703a20cc47e7912d20c102f653f84ff152a26bc110821f01ea03945e48be517b60d9c05e40f59faa2d8480240e58122018414180cb8b1e2f8a05ec4b509163cd47cb85331ed502d60588025178200dc06485510ab602b421c8e3f1c7202f4409856f1c16086405a81e6817b38f45f284b51bba02de79a848a80f303940748e14806f02b405e823300ee039401b407780ee104c20d907e80ef41f420a9084806f10e401a823301ea02f40308041026e154405684ff006e032c801903d225a41940c383310b3e1a340db4037887200d411980f5017a13fc0568041026e14cc01b803d004a01e405b8189207a01dc197807a81eb022c0488fdb1d8101e609b828700f20a3481f407980c204dc39c82870cb2302c03c40cb89fe10e40568041026e00d429980bd046600dc2a88b61007a01847ff8fe1200a02440c48283184a2ae434681b71fb60a6c6098e92806f01848369071206641cc048841301d206241418c250d1a06dc7ed83311d76416c01b912f050e3fe205ec439006a02c406480b59fb6368c0bd81751b7603ec6ee4041819215442ad80b10aba02b421c80250a42)) (q (ReplayFast.packedGroup 6 0x29e089884f0c0a24bc2f982c9001a04bc053809b126612740da409b88a6466c04d848e825f155485f41138c0a24bc164800d191624cc089849d1e520dac081c55b127100062aa800081c31f8c1c640d98fc209e2053d1c50e32122a023c21919861f343e2402f8432330c3e689a48003158430282c900020434070802f03e6029c06c8c8b05b20f540238203040e074206cc53300ba1cb40f840a7805e043402a80a70a6606045fc40a78c0a00bc16481f301c2043464582d9008e080c33780ed00aa401c053840b1eb9026e081813c808f0a7c45c402f8c0a0b2401787c101c21f240a3800c805f20ac070810d0c0a0b24023802f001a06f40439131018a007412386050592011c0708ee105de1c0c08688e8805f011c07085f30c0a0b242ee802f0136190c770409b8c0a0b2407091c5021a006c89888e8805f0434097809b005a006c017845b027a091c1269131251a0f5406c86130f920ea42ea81e70a260ec41d68d8d17f621e204dd1c5026a030c04388e8808f038430282c9008e026a09ec45b005e006c0fe8c8a808f4714086800d027a006c89887c90292011c0bc816c827b04d4061808703f504be2e9810318be083c8cd409b821a17cc30282c9025a4a347d9809b027a0032096c4531916123c1cc848c81c3043430282c90432330c10a8b61042e00740168031018a035406c9131025e04d4096883f251a0c4400640018c0a0b2407086750432330c10a87cd16c2085c00e802d03f21f1406280d5226204d4097812d0002003411a8983130a0c344cd412f814e005413840e18be6181416485dd025e06fc38185b901c2073c0f6919b091e040c10241ed80aa181416485f3037e116c0f682ff014e030c09a820c83db181416481ed0c860cea0f6c605059217cc0df820c839f181416485f3037e1c0c0e740e18c0a0b242f981bf0e06073c0f6848b0912174c07041ed8c0a17cc16481bf046207b4610821083db17cc29885330c0a0b244d685dd002a21142bb81ed04ea0cec437869505260684583832c846318141648bfd042325c4106c145001903862ee85f30c0a0b240df85b9040a116c321833b05fe0382102c847233504be2f9860505920474102820c823b04bc08e83a9236a114c32e420d8be608343028211046200bc5f042318c0a0b243218f0284230b242dc85dd042204d432180d707523b842b542119842073a107ce03026908360a2860505920032103cbe10ab606020dfc1bf023908160439131018e460a0fec4730a5e0fe20fdc7c9028e073a0dec1bd0f91013e13c804f0fc107ae5fe8ce483d31894238416f82de49220e8c87511ba0ecc1d88ff88387070c8419077075e391a0e1c1c320e60ec471b41c3875a0ecc71f41bd839e06f40e1813d0f61073e3dd88b70442087c7764047808e376c10d8dd8838706f444041bf88a6157a0dbc89b0df1067e10d8dea830f302c61441738a9a2d820b7c02d004e0dd437f416981260dd43ec415f89b6129400583810da5056e26b842882af130c27086368227044c499414b86d211a209ccdc90019010e02d812f0232010c7d44107820e0bb2096cb610e1503462ec80d0807700ec1744129812e2b72084c45906b503d6769810881cb0eac45740e18ab607c206ec2af0eed032e0648a7101ea032453880cb0aba0392065c0cb016e02e478180b7019229c40fe80b914da24dc17f8fe3060627e40648a71016e02e411580dd0632090c53983b90b1e1e2a06eca0f1692210c38340cb819229c405c80cb01c60392065c0b9016e0bfc42880cb14d6177c0648d8514e229b42f38937103627e42fe87710d8a3c0c17f83030e0e283c18b87dc819703240518a70819302dc0a58561017202dc17f813701c202e405b85550ac228d449b807514da27e410180c91e061f347008147028236c43668dc481930cdc3e68004816f02dc536855114d6028c09640b78a6e288c05c8251102a02dc53985eb019229c48d187730ee21df436890950d8a1ba44fc807b1b5232e42b285970196283c909908d241a06240748284819702e403d8c4301c903260658a53144602dc53989f90612158451a80b90a6e205440c855b14d624dc285836b016a080c1dc80dd141e03245a4854b041e0a6414e82c1030605942cb823081bb1e8c12181db030237545b085290ebe1d147fc86ab04da3ff2065c9f91446158451a80b714e6182405c855b14d624dc05a83b90c26005421481c309821a7c52240b78196184405b80b9002a206c2f88ed9002a18ec55a825a816f032c2f880b9148a02dc31d85610ab60c0c51a8a6b0a1635ac39d86cf1136297c4b9850904560e9c50740b7819604a44fc83b90a1e291406585f10a6e288c40d813914d635ac39d871f0d8a1d1c102893704de080c9338591016e283c8858f13026e1c9418184f914be0afc06e8f55106104e62ad80cb94e214dc03d81d3019503ee2c2883a8193032451140b9816629c42ad8a6b027229b407d8a23017227e207dc139016629c42b0855b126e28d45358a6d132203ec0ab8c0681f704e449b80fb14d9055e03a814b90ce231a09cc0b3025b155453841298ac228d205cc991126e0a6c2908991126e0f243d98c6681670394059881b017204a490e8ee3076a21f401a4129817203d42fd8a6d243a0864065c9f9126e0b340ab40b981ea29b42f389910772) (q (ReplayFast.packedGroup 6 0x22c8d0418f804a158a0b0cf7902ea3a620a5c14b069502661b3881e80df000404c862900de14842aa8a21131e07c4258818f126a1d1414d86ab02c208a203fc07f24c105fe2f886110bba06da0b0c0711f7a01fc11b4115838e35e204cc115087217c404c81610c760684789416d9efa237a04cc5210126026443f88891a32222c31284cf07b610320b0c11502731ff430885dd22160a4c00a89d504e904564a98114809f35dc02740d39136184493889bd01a627aa08ac0a1022904864a981158c2200543b0410f800233aa037ca69021e0454037856114cd04562ae854f1711043e519855d01462982086c1f10b49033e12a825d1f5d02de6a4834d04b23ed2059c1ab12c90246526809d1331023e1dc8a4d14ce285c4428998811b180c3b987210e220244046808e8123138c2cb8ec680c301940308226811f022c8e8808f14a20c2c22784510c91023e0458467089a112c8b3408d8c061dc484a87730e2208042cc812111ce16bc2338a50811702343b9808b221a1fd2046c08f011602340128090811b023404581b10165023e047808d065e033c0d880b6819f0234197808b0bf6014a046c08d021a022a046c08d019e022a086c0a3011a212c2f485ff0115033e2a88fa7105102363ff808d011602460518820811f1c84067408d811e1dcc39085df1afa130401280cb011a024440884bd09c2137c805883682130d8445e408f811e1dca067c08d0122073a047c6d1011a023c3fa80cf0ff1022e09c81090fd620cc2ad87cb01160584414916310410426086810902f21ffa086c10d09922042086c833021e17c404680910c72137c0868729097a2042086c16d0d160234045817f021a04520e7c811185620320b6c1391022043c419808d0122449440687290db2043c41985dd011e1fd484687f905fa1bd4403816d0a1211da087c833039e0324408888f021e05b42648091011617642c483f4821f0054419810f0202201a0e7c1b1027107362ec8a9082db04243ff81b1104205a601280ca82c31554419413982121ffa08ac4d708f2225442790b10a0e34cc52c410f817632da084c0011065036e44d8bf5149625cc2848322817b17845748d4c80af0c743754053804a10e4024c2cd00ae0364029846f1ff6012406c805708de028400a84530bc202f408480db021e063403d410f9f0e0aec55181470d2e29fa06dc0db00b617e432d814d056a316c249405380ae014c06c8db9017a0454084810f1546051c8a8816b0271051e5a181b1177904e61b48ead02ea3e32087c117027201ea084ca3701462e4c0d88b3881b70d447d44057859a322c06c845300a6015c06d80d9191649240b587ec81b7035c06d8133238a0b4c3f640db8916269c246405781422a243c880d911e5014e0298093014203642298a8901b60b4c64581f302de2f9c02b879100660d44359856281b72a243ec815d0179034e2b583a88143178405080db0162034a05ec1470146202a058c5e10142036c05880c701b2005444d851b07c2305c08480bd0ac504262f080a101b602c4050801502121e1428d851d11360f8463a81f522a9042600c816c81b7028400a85e11516142405040c78142005428d889b018e090c4b940c78142178400080d2814317dc00a84530bc20284063824f0c22156c3038270818f17dc31d80a10ab6036c0638c8a81b7005406c861110a21f544278a76818f114c30880a10bee4324145848f018e0bdc06d855b1831036e00a827704e2092c4a1835d0bdd031e00089c68143031c03d81cf1dc60282063c835039a05a408781d50bee005422981fb018e036c24684fb021213e206dc5f7002a04cc0988033021213e406d83a30911042618f823b03d9031e0e681d502d2043c0fd810906ea031c1898161002a387a0b0c10f03f604c401985f7002a1b7c1bb813d04ea095c2418f10821307340ea8169021e07ec1ba85f70c22036422985e1091e04241a882b10d2a0e2c17181608213114c0e685f702d2043c0ea86110bc211c43cf822f02120bac31d41fb802a007c752824a83ab07340b4810f03aa024c00f8057049507560e681690126043c1ba8348821f17dc06c8453003a00c485082af021e0fe20b4c1cd0bee184400a84530bc207540fe81fb01260dd40b48053191505a604981690bee18442f0835700ae18f47a041fd8bee114c2f0824e83f7005413a40a18bee114c2f0824f21c6028411741f38ed2322a050c611002a21443ec80930bee114c2f0887104e2028486a877703e604c408a815483e7178401982b30dbe45220e6c2d1039907b632b838905e907366988953028d068e0d18a16837f076c29d4139837e169206cc139039a03640e7c2d11a6106ae9148278827300540d5867901b204e41be880b039a028c06c8146839b03640008cfa82731574645813901b21e2209cc0150c5a322c06c82790fb2082c0618aed027233fc00082d1027103661e2855d155a114c1bf801504c603620b6c029129a05b20dfc1f5039a0f0a0dec033056249d20d5c62d002a114c30985c10b92173430e8473155a41d404491350356082c13c41ab8c2624020bcc1b1019505b60fa82768293255c0d8897a828f06ac475413d8a2a0d8a09ac2131a2a23ba097c3b90b0e262208ec1b1144d044e28580a4814f04740df40018002158430285f30592029c0df85550239) (ReplayFast.packedGroup 6 0x2f41f48483027632641ff85370a9a31b4684821f0cd6339c0f883c704a201640a280de827700f402d80bd090632b46c58283087a0fa407385df0bba360c1a28563082a00f421385370a9a0f64684856f032e347c3b18d5c817b01ac073803d00b6109c26f85b70906362c6568283027e02f403c804b1b0610547aa81f5198e03c40b540bd8bbe17742f0813b1219016e03585df0bc202f402d413b979604f41a9411f80d6177c2f0805b870e016a05ec5df0bc21884150803d0b6e16f421c80bd0217491c24740bd807a10842db810b1b1100f62db85bd007a122202dc18b07660ec46b2403d8c42141c05e811f251604ec02d841f007a177c2ee83a4807b01ac2db85dd0bc216f41d4848d0a9a00f41d98ae9010a053c643403d8bba35b4684803d05a20b3409b832f11b104ee94585df0bc20e1c204835111b649fc636817b191d02f6945806b0bbe178469c80f5070e10e493f40178a9a005a02dd28b00d6047c31085df0bba17846a6850707660ec405e8d451a8e016c0ae412f84ba04ea08fc5b70b7a12340978c3101cb306c31185dd0bc2021460280f9023e339460082791822097445980e5087e01aa097cc1f029e3b6a080ccf9043e34aa00bc101002e304410f8cce802f088400b41019836335410e8cee81eb306c1d98d2e81a32a64051894880f31884940405b80b62602035c06b03da28e2034c30709c2186c03487ad02ae1b641e685a905ba305c03c406b80d603441dc406b80d624bc3a481f70b2627c2035c0f50ab628dc2ec80d103b201ac0e240d181a204bc50d40d182f203d40fe855b146e184c0ec806b002a040433c8a2f01a228c20fec0f50ab607640358a37125e044c4c441f781ea153c51f41ed8aaa03d2097c00101eb28f407a80a3146d03d6012880f03da28f407a806b13e217a40978d1a83db07b40408a3681eb03d451b81ed814628f20ecc841101d03d607a8081131103d651e80b701ea27c42f480250a2617fc0658a31147e08b451940f584a202dc4f8851301ea00942a8892f143628fc4078a390d6e215c41c902f140d03d605681db13e2154449780f5147107164ad875a836b0e545294169836a02dc0b441b58036028c4a9895e833b0abc5ae4195893607f20c9c5d704d105a600d807a816f020410040579a9202dc5428ea28037006c008805680373b8c00d85f70dae117a057c3b9015e09bc4c141618b0e0ee200dc057004a015c01a8ee310fa487400d85511b262eb481289b68037006c02b40f381e607d209ed0fb0c05015e02b8ee30dae2a9a070cdd501c1015e4ff813d1aa20c6436b8d79156e17d42d2829102ce45b417f895100ad04f64ff8d5106321b5c2fa845e821718ec21e864c81eb453490a8fa681c7064c0f640cd8ab6033400881690aba06c450d8a2d094212e451040cd802200944d84081810200442a88b610ab60b3400280a9008b011449640a9804a05e2040c08101c6177c00a89d514ed02062ad8011059a00942a8855d15f20204047cd7714ed02062ae80350ab615440478081127d023e2a88577042a156c00882cd006a001453f8077927e080c5004041803a02a40d54011832a004407180cc80233c0c2ef82ff0c4e042c2ae80f5004a00441218c752266235a008c10b052603d400883030bbe0bfc31381950a6209ac09e85770aa208642ad822b004a157406587fb22da250c18b87fd213613742b985d50bc634c4168824b011e0e44020892f128224fc49a84a10e69010602085ff0ee61de43b887550e9a425403b83b902c2164c8f78a6282c329a45408689149d01de4f884a1140612e45618ad700ee2b62020ca7f02c22bac577804115910586101832b02c1065609e802505fe177c41585350b9e172431389d5154211d426e413d8a660f3a09acd771055042e17f856d04ea3f6c17f82750bbe038c4ea40f58ff61e1405080250bbe438c21e84dc819b184c84d88fc815f0ee44ca8587015e0ee430589bb1a3502be01284cf0171026e306895c812b13ec0ce9270808b2b2c4f740438402006c03d855b106a010c0228377068101162fb84530aa21574021855b1136006c1d480450abe18f447790a108de21dc90140458aba1544085801b0bee0b34645812d1ab20332021c4530bee18442ef90d5184204d40fb8c8a8037114c021801b06fa15442ad890b07360e041c280af0c22177c02285f71dc603d463f9233025a34a40a888e90fb63ba40da83b1125d011600d837d0aa2010c1cd85f70135010e00d837d070218442ef80450bee010a022c20100360e042ad852f06fa154448580ad0bbe11bc6be837708da02540e28385015e41d44168a7f0736184431e90bb008a07642e3863b066a0204002819512da300a09ac059040d023e22a84b6803708044168ddf00360c643e7401b80361b5c2ad8025105a154409a82010bbe17dc3c28af308a610f42ae82670d8225641b8813d040e14d401a808e840f184484c408f8a2e14c412582d1147a2c044b6864e80371b5c2ad882d0402377c00d85c30c72099c3c2843d12b214c401a808e8037007400d82058566095a100cc7506c2253490e85f717ea48fc149825a83fb1284529408b894202e201dc08b0075001e045800683f7022c8b341f5811619c2011c08b004507ce0458dfe83db022c66b41d5811619da0e7c08b23a1071e0459146836f)))) (q (q (ReplayFast.packedGroup 6 0x3f4208dcebf07623f1c12e8eba819f061c01480970126461c094810b0f8e35c41d883b3019e3aea085c1d10f92079c3418823075a067a00bc0170fdd034e00b80d28213005c2494101802e15aa07fc017023503de00b90e281e3005c84f40cd802e0632062c01724f102e600b8ab2815f005c2ca40ad802e03fa04dc01718b5023600b8d7c8117005c86a4061802e189a01ac01d003e147a005c0e70aa2039c01a8081001605a40358025032a175c87585fd0ee61de43a680cb0772018411f904f015d018611f8910806b039c040806101ce154401a805f1226002c0b4805903b601ac0128195137617f43bc91d70eea238c2eb80b90136022c4a08a811336280c101822504460ebc13083ef1d25022e073800b00b201ac01281950aa226ec2fe8513045a039c005805900d600940ca84b914a501860738551001601640358025032a26ec2fe87730e221c3c52984b902d2297201ac06b01ce009400581950aa205a44dd85fd0ee61c441b280590e1e2974073800b00d600940ca8bcb0a2615444dd85fd0ef2475c1b287730e2201643878a5314ae175c3ba809b0e42022c4c68061006a31d420183cd0a66238c63780f102ea075a030c16904be07740ef806114ba069c0d7808c811701643878932806b039c01a8169019a0312005c0e701ee002c28980ad0116031689580c3a38231d2045c0e70016144c05685330fe1002e07380f70186022c1c0800b232a05b2045c0e701ee0094035808b01ce03dc021855121d60402061c0e701ee010c2a88025018a030c21e8371006a30842998c490f221aec0b5807b0b8a171c3e881e9067504066bf85ad0d3503de04080e681e3144c0128169019627d4501822d00b1039e05180138026001c4fd406f81d2071a009c06b002e028c4fd80e7003629ec49c915b0ee61b440788167132613646be8a11002601bc1dc40f18036028c53d915b0ee61c443ba805901e210e407ac5d7148e20f43d340f180b2028c21c8527148e1ac452a40e7803629ec06580e58942034625c8058818321a4508406f90ae01bc53a40bd894601aa043c0670a8501be8ad87730da205c49354059810e0094530808700b202f406885d914ce01bc4fb855514d2298c30483090bda10e452185ad087603dc26b8a50817b030405e858b14c102f605e898e818302f42ad80d1010e27642c580c0817b005c068808701ce02f45ef85830b122f940728bb681cf156c00b808714c2160c2c483b9148603963098015213d037e1b5806a81a3034406f85a503b616b452185890849037e21c808681a3021c0128a60818300945ef40bd804a021a02cc0591441021e02c817914410216040810902be0e04005811707bd016e00b8afc80b3005c0008a6701462984008898f13ee021452880250196006c53486090bd2021c2ae8f310b0e0ee428984970bfa1de48eb806b206224d42a88a6311c6215c1018a0d05f635f402c80bd00be076c0f786a9044a0154130805b1d2102f6200857a810f00940658a51092e40c4008898f003629a40438a42810b009481880cb0022263c00d8a69010a290c04384a1012b157403540878b1a373a042c01b14d240bc2a88a0d14c6215c49a407d83c2472a03cc5d90b120734857886b21b219542d88ab080b712848ad87710d8a1de43a685e5075e430c2a285430c5e1bf202cc02d048a0abc7c9819c800f028c5128169000e012e0518a7a800f001c184807b0bd217fc3c587bf0ee21df436286e906660a0c20d83090aca0624074859d007b1b8439781d503e6019415f40078bf614dc56a80a3036217a42ff877d0dd21dc436283090f16165c3df8893066606a40d28007235a25e410191a9057e0ab4342403b81d206240e3403986de14ea00bc017079600e400b84af007a31dc31180171aee00f413c803b0bbe1774613812724fd00e6035803b002e00e46a383ad2176351201cc01701de012c0358039083e35143578d2719b2005c0c88005043606ec09b85df0b7616dc31185dd0bc216f490f8ca1091a030457f8d43034216ac2be82711a2601ec12989e706d62742025c0171aea320201dc01701de0f2c00b80871aee353401d817b18d900ee01d8016807b312c00b403b82a6323a01cc0170bbe178493e4017802e10fc01e8039002e1774210844100760b341fb88588077307c69385b7009616f400b848f0072016c1d580791aa60214002403980b2177401d80591a56016c67c827f1846039c08080170756177c2f0832f054a1afc6468b5f17e201f401c8cdd026e07ac641405997ea16fc04a862305e60cec02c4095807a012c2db85bd0f79021620c877a80f3012c6bd8c890d9a351a02dc05b002e012c2db85bd012a155c275802910b60e0a02dc017087e00f402585b70b7a042a02cc5df0bba0342025c3bf002d00ee1668d42802f00f401d8483002d00ee02c805b0872047a00bc01700d6016c1d985df0bc2016421c8387194a00f40c280f51ae60a0c0a180e7084e16dc0258d69082a008c01d8cfd02e6338202dc01700b630240728085180a053c60f405b9836005c0928c37050600f421085b700b201e421c804b01d20504616841503ea3d54078816b1819016693f8017986200f42ef85e100b6109c02c8d391ada0e1c2ba8351163e120c1f48c6d11b637546568c8f002e04bc67340599a72016c01e85df0c46) (ReplayFast.packedGroup 6 0x354400d855100220c6401c8555000e06940a183b900b2143454d873b0ea604340d080fa807300442aa800a8023154400d8d510072155400f81770036154401c8555008235e44a9855711e603b400880068083254c0b84039807215540b440398aae00e400d8d511af2254c02088a3245d01062aa81a503e235446bc8de900d617d43088013160201d42a4854d001a031430b8355027a42b201cc5550599006e01c8d51022a254c308842d087a15542a885ab000e39dc1dc860b0b06143400d885104ea2f2c0d289c4803715542a88007022a10b46a8843d0b5639dc1dc850d0c16254c00d87fd028a221c05981b300b2028c26180a48037155408a842d1aa210f42d580390aae0c6c166801b03fe015c139804a803715546a8831b059a0a5408a842d087a16ac2a88039002a07c402b8b01003500e66a881150126155407587fd07fe0c6c14a8293182e0b341dc84610025007e0208039003e071401c800b01020122020c0411cee069c00582cd0f9a01b201cc2fd008209c402a801f0016076c01c80db07720204005808880730154020801f011a020404b80070072162408640978c12025201cce77034e001c28581db1796002c04b80f50072287a04bce77034e142c0ed8bcb0a7606c40cb408d803e002c0ed805507720204044c007028e14ac0da4055886a015402ec081000d015603580590082007c02a83b91cee069c285805d01821e8c0ed85290e861c5c8af80ca80ab007c2b2805480db01dc002404184860ee4305801f00160104035806d0102001c0ce850d02e2051c1b4886a80db007c020806b0486015602c817300160ee43058081038a001c7a985830eca1c4c065800722be0e52020c4350aae069c12180811ea6001c14980970456007c0b8804106420e0a020c3b90b0606bc2d1401f8082007c17e809b004a09c402a8bfd0c7d015617e80dc8083007c17e809b156a16d200fc2fd004a001c30a867900b61c34121843f00da0ee40ca8432802329dc0ed82088017004421c8f0300220bfc3fd8431088621c4149885f001601044d1400b802234c401b805500160b440c78155182e05f48e04011803e015401b82ff00220e1c005806d0cfe05b200fc05500160bfc008801f011220ac0c0808d07fa0b6c02a800b0022022441581db006e2f2c1048006811b03347a24089885a0bfc1ff840b01ee018405d808900b221643b7401f806e015417f801101c2007c427872c80bb0dac060400b85fe00440058134806f0bfc02e84d70cf203343dc808d07720154781812b00b20bfc197825122e61edc01b8d77162a19f4337868f04fe01941e980e9065206da02ec2ff0ff6004405880ed105606ac3968d310302017412582d08163004402a82ff1e0602c406b902f11e6249c36a856281af01643db913310b2111442880bb22e6453c6bb876e80ab3c0c0e3882b03720ee42208055047a075c06b82ff019a1fec69889b307962a840aa82d0838f071c3fd8aa683af1fec1c141c781b206e41dc80550486064c21a81db0022001c2ab81a70a160bfc06684c1021a067c2c4853a80ab11040dc83b905fe03343fd801104ea09c44388055080a2ff41cf41b9886a11040dc87fb0f0906e617f844110e208ac21f81710aae004400381b9034e15940d741c581020ee400384db155a05cc1ed4007800e29e203bc00700ed06ee00389b08123001c0484149800e05220a3c007028d068e00381a2835f001c19541a7800e29fa0d2c007184d0686003884c833f001c16b419d800e2afa0cbc0070c9506560038aae80db001c0364193800e1f7a0c8c0070ccd06360038a988317001c9314173800e3d3a0b8c0071f0d05a6003883482c3001c4174145800e2262086c007149903d60038b4281cf001c51540e5800e285a068c007140103060038a5a8167001c3f340a3800e1fca04ac007150d012e00389988037001c4924013800e24fa005cd770165001e0518013001627ec53d801b000d004e005801301a2012c04a80a314ea27ec003885701810346005804b0bf6158c00581f1086a1692025c5510289004e0058013021a012c31680e680f7132402c404b82d2012c06884d300f503460518a5480f7028c151404b8026028c0b08992802705a402583b9002601ec21c915b0ee6028c58180e5032501ee009915b0eea028c02d80f500b1004e065915b0ee61b4405185d7099e01ec00980d1092e03645668171163501ee03d87fb0146004c21784410c8e3c0a0b8c3a111210396051883c812b05a44a08173012a03940b84173814624e20b8c0cb0146009449c400b8aba002a0b6c4dd00c1059e17e879482bf183402c415d89c201620a2c55701cd01f64a980c90002125450f855b14aa15544a98145179607c41d58aa50b160a6c68e86a500fe01f20a2c3c9092a08e2090c0a1002a346409c8120828717dc2598ee301fd04f623688da81e73efc6f58fcd095e1c0c077894b08323bcc09b80f31e7d04ee85d8d7701de020c743804d02f63bca097c13b1bd504a64cd8941140628b43da8a808133207c04c89e0824f049c094812f04a604ee7e383b11f9504be80d83b10e3904a609383b3075e1c741298fd0824f049c08f82531c1e0eb470541279bd6094c704411b830e046c0938deb04ba3682093c11f04ba369c1d68da2823f37b41d68df08237046c1d983af15ce)) (q (ReplayFast.packedGroup 6 0x17cc2aa812d0266000c54490bf216e3c9a039c5f3021e10a40ad8453000615842f984db0ece053c246848f084e4762024c00105961d9a00cc0190026044c0254037806e0122035c55900a21f22034c6090f061c7c34e401f803e01840868179009601ec0018025012a001c30481cd0d721b8c0094061887205e202ec3ab072d016e1db806a80ab0e4c0354053875e01aa028c3b100d50136039806a80870ecc035404180ea01aa015c36d00d5009e1d6806a80471254035401f800600660118019003e0ada011c00b01ce05e4011800b01ce0254072830701023d4c304801b00f61e0c38f86cf00a6030402c81a308920b8407e84be8047039401183b9035e069c03d805900360254304800b01023d4c3b5874101ce0c1c01380cb114e01a2013c00b0102001c02980c10aae340403540238016039c0408f53012a008c065802701ca0c1c304801b00f61e0c16381a314dd009e0408007012a182400d861505fa006490c809b00b619e40d384c10f46067c28581be8047016400580e701023d4c04a86090036055c18480d08037009c005804b0b1a043400180950b16001c01280cb02ba18642ae842b0a06000c04a80270016012c2c580070b1a0434011802501961ccc3908c7500b2006c1e6902f1e420302013c0e7004e012c2c580a9000d009e013810d0b120172013c4390375006e02c80e50346006c005804b0b16001c01280cb0222034200dc0e502c2039c183801b0e521c9c37486d90f36324c8e98a650b52070427284e70c6615a414481ad2425006e00d80238772161c2c1805d0095006e0738877003608ac90e857f000e0f342c58c2b18de012c06080530195006e30980e5060e186430482e10db21e74011801b221e1384065802501e2001c0e6810c803718642d3862b0035008e1838619169a342c2d381a7077a12fa00dc4bb0e521c9c36c879b14c900661dc860b05fa1854005808101ce001c7a985830a1a01ec3b58759003208ac02c80fb021a03c40bc40198006002c7a9860b000e160c03d87650a1a039c04a801f05fa0bc415380d10bda0c243ae80590006025417e86150f5a112406586790181005e85d877f009a322c008855503ca0f2c0778003003610e400b893b0ab60b1417286910002000c499801912fa25144aa896b0bd60c2430284d1004618d200cc55b058a0062011c94b0a3100660018281098a2a5a00bc0030ab600442aa90bb03ca0f2c357877f003a006c21c8001042a03bc00c8a1f004617cc302894b091e122c00b802b0296009a015cbd317ae02d45664023939e2f440f0829b07d63eda00cc0030ab600442aa90bb07961abc3bf801d009a006c21c8001042a35dc03580190056010c101804100462652021c09924a23f2a015ce9702f63c1200cc0030ab600442aa81e507961abc3bf801d003610e40008215003201044c9806b217600ac10183dd05361fdc5a083671f4900ae0358099005501062ed8ae313c62fb45ac8bbf0c120c243ab4019a17600442aa81e507961abc3bf801d042a0064035855b01de01c41b580270c0a252c24584f3132a05640f0827b1f6e03cc7e340278efe01341e58d770d5e42ec013802b859e04ea013c2031dfe05ec748401b83ca006a011c36b1d7d006e3bf804d079635dc03590bb01de18144a5848b084213f40cd85ca80230f2c357808e800b040c00940038006010400d801112a6047406440038082158403580050ab607c40088bf5000600a400c8027005602fc7218083019e0a5c0b1838c800701042ad80050036254c15e80410be218e42b0806b000a156c0f880110cea000c5fa831f0642006c021839b1932109c8da82d5090605fc0188ceb020e0bac09b8011245e03b4028805500463dbc0ba8e8a80ab019463186bd1bde37ac6cb87a11be6379c20a8c1280470ecc03f8fcd1f923cfc20a8185004501467d28de307663eaa021c00317ea0c84020855b0036004433a800503e2303c1658561063e01ac2f88639008605bc0b587fd05be03b41c3842908de218a021d22f038604bc08f81d10a7a0ecc7e8404197ea004400d87cd008100d61b4806a80373b8c00140178b9e0902002c5f70006001400b863b064204e400f40178006026c4a980a109b9001604082fd1a31000e00285f1021e00142b0806b006a01542f8855b00221844302867501a618e403b81210006123c0a88017070e21dc2038060802f156c0f880430be2061c88580b9024e2442001c017000a156c2b085f1002201ac308863900ee00d422c8827000635dc02885ca800700142f880550c7211f400b80030c09005e00285610be2004406980550ab6184431c8077024219d4302889b006a254c0a9828b091e02ac308801703e201ac7bd817d1efe0ea4247810b0236111c00d403580aa00142f8855b002218442b080c70ece114c675863902c603fc01a8c8b0516123c03bc101236900d6308816f02122f9c01a820480af022c159405580020012021c07d0f91006e48c8923123a132c48f4005802200143e68bf4800b006c00881a702d201dc00283b50599006e086801b016e0204021855d00d60ee44a980cb01820fc402c4041802200e60d382cd00d9006e00881a7000e3d4c2c4801b034a002c020803901a20394073860f158900e600589530291006e00385890022069c28589530196039426688728023) (q (ReplayFast.packedGroup 6 0x73c01e91ad0b3a3e3c10d90f7057e0ab48fd400f800e0102006c007002e27f2003c0130032163c1dc8009001e24a400380110a6e01c4314801b08c6003410f8042803714dc003801103a601c4035400d80e22d840f88167008e00340258ff900a23ff2008c5370b1e0042003c5370b1e001c008c1050771001e00a80190b1e0ee400381db001e18a416785370a3a1e8c10a804700be006a003c007002614dc2c7800f05722d84314801900222b9400e80090049007601080df00122b42008c01903e214dc5b0851d02ce334c023800d0042002402540078026001c00a80190a6e19b46f880111bda08546618027003a37ac00480ae803738ac29e8df88023378c29e8dec801f004c007858f0772006401b85eb0a6e18a401c8045005600c428e8167042a011c00d802d0e0e1b2c7fb874d1cca01440088df88057006429b8251180e1e3c0f081f100a601440048fab1f9639cc10a400f802600ac2cb8599001604dc184803b223a003c101829b0dce1a9c364822723520afc02682ad01c500ee00480190c1224e4499858b01be10ec54b893108722f2a015c58f0b2e1664015800504060c2429b8629077200644c9881d0a3a059c10a804714223fdc2a581230552060c14e82c103aa1404398816509d100ae184858f0b2e16642f585210bb2142c036802b0076018c03486e50846016a01dc50b0a420c242f5805500760b0c154805b877224ac0b3891080ab019402a402b8a160c242f582030056018c02ac0670d0100ae0368203061200ac15f81250bb2142c03782ad04060c242cb85990bd601542a187510e9e1d3437487010f320ccc65c81f509be04fc0a08e7d00b5015609283910916137c77a81a903e900ae2ec850b00da01bc15682ab04060c242c785970b3217ac29b86c70d961954364873d0e9a1e743738e6519720ccc14e818903aa166c37d805d00aa07ec0f1802b0a51017602e83cb078a0d0c29482211bf60864704406f8bd6182435086c7235101b628580070612165c2cc85eb088e16cc036820323520b0436584df0e9a4a24732406d8b660c242f5806d05861b2c01d874d00ca021a036c447000e018c092912900d901a6034833280db3bd4034c18500dd00ee32a86c90f3a1b9c887803b0665017e00d8a830069010e02f80431c32014c81d402380461f22021c0270086385202fce132066014481b405780062502025c04b01be015a000c00102510116000804480b30004560405780022522025c00113b9001e2f980068093000450f404780020c92020c001144d00e6000892c806f00045124035800228b2019c00113dd00c60008986805b00045024029911a27ea012c53308c5002e00082cb0015007e003860913fa156c4fd843b087227ca00dc0011526467a00cc55b000d005e2aa8006802b005c00340018002001a009c561000d003600680131c56010c8314013804e014c717400da0be38a4028905a80171814003c01f0016000c04a86090012030400d8eb500f61dac3a0800d0026155c2a88007034a0052009c003034e06bc0d38003012a182400480c100363ad400c800700b2009428980690195003600180950c12006c0048eb500f61dac3a080c1009603442f68631001a155c00985510316001c00ac0df0a59003600180950c1201ec0d38019000e016401284e101950026024801f001201243f883650006002c817801b005100260248009006e00340038075002a01ec003815f00e500a6024819300f600240398006802b00d4086400d8012012401b8190801301d40048a89192215440068c7f005201643128081009200546ac853306ee0d940018453002600b48f385c701a2069c3068013040601ec00d80cb021a024404a81111ac2039429c8c4e805b012402c8a89026204cc0a880cb02d60344166809511d2044402380e48053002402c860d0102012464880151ab20d94025810d012231746b1400d802a01d40248009151200348f682d10026010471280bd019500566458009801200b42998aac801301d42a8834700ea00242a98025091623cc01280030f21002600480f9005a00c408b8aad06ee00544a6809f006500560048031026603e40b58049077200b40048031155a0ddc08b814d002a03e403a8453007200a485081bd090e356402c83e500ae04341e8809d1d8a36940288ec080af01240254039955a0ddc024816911c900c607c91c5244e2bb406a81f902320e1402f82490ba214d200ac0090702017c0424009802a1544004401580620054024811705a20c04913833c801303e408c8049006200540d3814f0012238c0364009800600240d34031809200c40a782d0806301240188381067203e41c286df010249cc5fb803904ae0cfc192818d101100e601685cd100900c6556802d80ea18942378031005a14d41a085d10b86145c2888039067218f4053403993863eb4125402d8c4a00e401680810ed900e630e853100ae00c442e862500922d8419f8038806301d402481990061015e22985f9157602b402b403188de14d4312808100621db4016c02d055e072c0e48f92806311bc2a88535034e136c04080030eda00c406180098772143c00440758aba155c02481a701b201ec0d280070a1618b40c8800307e6025200fc01f01cd00261dc80d10096025407281af001101ce0d290d8809315840398c8b0092) (ReplayFast.packedGroup 4 0x4800d000618240008933002e001449d843b00c224c2001c0570003000c0008019002e29d2001c019001a14dc000800314f6001c4fd8029061236a439587970b620f9a000c0090022000400980030016297406f8017150214840068a030406003c39d86c524ce286417e809b005e013c46a8dfa801f00240058003002e2a04285801314ba037c23f8d6f0a52293c1dc81db03a6003a008c0090002000c00b800b1502142c0098a5d01be003450180111ade14a41dc81db04421e8c0918a1880230024001801700162a040098a030002297406f8521001a1cec3629267143200440b383048003000c00580170001004600484c101362c5a005c07b00121484005800d0c12004c00b8015061236a42f687970e961a8c52b80df0022032c21c80791491005600489f50022007c065401183620036009800d003200da006c017008200340018034801b002428580390092037c00680310b160164296873b0e8e001c6ca8032801b000c01a8019001a005c020400d806e00e400380330d461d243a8865510f600b417e816724160ee2005c017000e29d4003893b000e01040068007001616240308a48801f004c21c80150046032a005c5d9001604dc2f680070c12003c184882500f61e0c01f86350d8a0a0c074841b0312)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34218 : (runProg 6 (evenMask 217) (s34218,get4 s34218 0) p34218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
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
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h78 h84 h90 h91 h104 h107 h108 h109 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s34218 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4264 u26 26) u90 90),(R Z7614 u108 108),(R u1 Z4 1)⟩,⟨Z924,(R (R (R Z5325 u26 26) u90 90) u91 91),Z924,Z924⟩,⟨Z1955,Z5954,Z1955,Z1955⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6814 u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z189,Z4562,(R Z7827 u108 108),Z189⟩,⟨(R u7 Z1137 7),(R (R Z5411 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2232 107),(R Z6130 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,(R Z6928 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),Z4861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5519,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u16 Z2461 16),Z6422,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3658,Z7100,Z3658,Z3658⟩⟩,⟨⟨Z705,(R Z5189 u84 84),Z705,Z705⟩,⟨Z1755,Z5671,Z1755,Z1755⟩,⟨(R Z2771 u119 119),(R Z6652 u119 119),(R Z2771 u119 119),(R Z2771 u119 119)⟩,⟨Z3868,Z7337,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4291 u26 26) u90 90),(R Z7669 u108 108),(R u65 Z25 65)⟩,⟨Z982,(R (R (R Z5344 u26 26) u90 90) u109 109),Z982,Z982⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5992 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3205 126),(R Z6841 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z285,Z4732,Z285,Z285⟩,⟨(R Z1205 u56 56),(R (R Z5435 u91 91) u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2259,(R Z6194 u28 28),Z2259,Z2259⟩,⟨Z3505,(R Z6978 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5068 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1595,(R Z5562 u109 109),Z1595,Z1595⟩,⟨Z2560,(R Z6480 u108 108),Z2560,Z2560⟩,⟨Z3735,Z7139,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z751 71),(R Z5216 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1799 107),Z5700,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2850 u56 56),Z6723,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R Z3903 u84 84),(R (R Z7394 u108 108) u119 119),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4330 u91 91),(R (R Z7719 u88 88) u108 108),(R u1 Z41 1)⟩,⟨Z1056,(R (R Z5363 u26 26) u90 90),Z1056,Z1056⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6032,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3317,(R Z6870 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4788 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z5454 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2348,Z6268,Z2348,Z2348⟩,⟨Z3548,Z7016,Z3548,Z3548⟩⟩,⟨⟨(R u16 Z553 16),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R (R Z6532 u88 88) u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,(R Z7211 u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z828 1),Z5256,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1851 104),Z5739,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2954 121),Z6748,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4121 u84 84),(R Z7524 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4462,Z7776,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1092,Z1092⟩,⟨Z2147,Z6068,Z2147,Z2147⟩,⟨Z3357,Z6898,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4811 u91 91),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R Z1471 u30 30),(R Z5493 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2404,Z6370,Z2404,Z2404⟩,⟨Z3613,(R Z7058 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u14 Z602 14),(R Z5134 u84 84),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u65 Z1704 65),Z5649,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6592,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3825,(R Z7274 u108 108),Z3825,Z3825⟩⟩,⟨⟨Z877,Z5296,Z877,Z877⟩,⟨(R Z1919 u109 109),(R Z5828 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6775 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4176 u84 84),(R Z7581 u88 88),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4272 u26 26) u90 90),Z7620,(R u1 Z12 1)⟩,⟨Z940,(R (R Z5329 u26 26) u90 90),Z940,Z940⟩,⟨(R u104 Z1963 104),Z5962,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6821,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z194,(R Z4624 u109 109),(R (R Z7839 u108 108) u119 119),Z194⟩,⟨(R u7 Z1145 7),(R Z5418 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6142,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3455,Z6953,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z431 65),(R Z4881 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,(R Z5524 u109 109),Z1560,Z1560⟩,⟨Z2507,(R Z6434 u108 108),Z2507,Z2507⟩,⟨Z3672,(R Z7107 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z5196 u26 26) u90 90),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1760,(R Z5685 u109 109),Z1760,Z1760⟩,⟨(R u62 Z2789 62),(R Z6672 u119 119),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3876,(R (R Z7349 u88 88) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4295 u26 26) u90 90),(R (R Z7690 u28 28) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5348 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z2057 104),Z6000,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3211,Z6848,Z3211,Z3211⟩⟩,⟨⟨(R Z295 u78 78),(R Z4766 u84 84),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u57 Z1248 57),(R Z5439 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u43 43),Z6208,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3512,(R (R Z6988 u88 88) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R Z515 u43 43),(R (R (R (R Z5073 u26 26) u84 84) u90 90) u91 91),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1603,Z5580,Z1603,Z1603⟩,⟨(R Z2584 u52 52),(R (R Z6496 u28 28) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3741,(R Z7148 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),Z5228,(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1814,(R Z5709 u109 109),Z1814,Z1814⟩,⟨(R u57 Z2941 57),(R Z6730 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3988 u26 26) u90 90),Z7495,(R (R Z3988 u26 26) u90 90),(R (R Z3988 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4344 u91 91),(R (R Z7737 u28 28) u108 108),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5368 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u57 Z2089 57),Z6040,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z6884,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4793 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1439,(R Z5462 u91 91),Z1439,Z1439⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6280 u108 108),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3575,(R (R Z7033 u108 108) u119 119),Z3575,Z3575⟩⟩,⟨⟨Z561,(R Z5105 u84 84),Z561,Z561⟩,⟨(R u1 Z1674 1),Z5612,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2643 116),(R Z6544 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3786,(R Z7227 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u65 Z843 65),Z5266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1860 116),Z5748,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2958 121),(R Z6754 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),Z7540,(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,Z7784,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1107,Z1107⟩,⟨Z2159,Z6076,Z2159,Z2159⟩,⟨Z3375,(R Z6906 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4832,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1481,(R Z5502 u91 91),Z1481,Z1481⟩,⟨(R Z2423 u43 43),Z6392,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3619,Z7062,Z3619,Z3619⟩⟩,⟨⟨Z625,(R Z5141 u84 84),Z625,Z625⟩,⟨Z1724,Z5656,Z1724,Z1724⟩,⟨Z2723,Z6606,Z2723,Z2723⟩,⟨Z3837,(R Z7310 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R Z888 u26 26),Z5302,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1924,Z5841,Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z6796 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4187 u84 84),(R Z7589 u28 28),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4283 u26 26) u90 90) u109 109),(R Z7636 u88 88),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5334 u26 26) u90 90),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6829 u28 28) u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4648 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5424 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z6156 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3471,Z6963,Z3471,Z3471⟩⟩,⟨⟨(R u14 Z447 14),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1577,Z5530,Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z6452 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z7120 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5201 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨Z2837,Z6713,Z2837,Z2837⟩,⟨Z3880,(R (R Z7358 u28 28) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4306 u26 26) u90 90),(R Z7699 u88 88),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5353 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6014 u108 108),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R Z3232 u64 64),Z6856,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4773,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R Z5444 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2304,Z6224,Z2304,Z2304⟩,⟨Z3521,(R Z6995 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u107 Z523 107),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u16 Z1614 16),(R Z5590 u109 109),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u116 Z2590 116),(R Z6504 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3757,(R Z7162 u119 119),Z3757,Z3757⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),Z5243,(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨Z1827,Z5713,Z1827,Z1827⟩,⟨(R u57 Z2946 57),Z6735,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4006,Z7506,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4371,(R (R Z7750 u28 28) u108 108),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1076,Z1076⟩,⟨(R u57 Z2102 57),Z6050,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,Z6889,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4798 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5469 u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2365 62),Z6352,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3591,Z7044,Z3591,Z3591⟩⟩,⟨⟨Z580,(R Z5114 u84 84),Z580,Z580⟩,⟨(R u65 Z1689 65),(R Z5631 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3792,(R (R Z7244 u88 88) u108 108),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1879,Z5774,Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4134 u84 84),(R Z7548 u108 108),(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4488,Z7800,Z141⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5401 u26 26) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2183 u108 108),(R Z6100 u119 119),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z4841 u109 109),Z387,Z387⟩,⟨Z1495,Z5509,Z1495,Z1495⟩,⟨(R u107 Z2433 107),(R Z6408 u88 88),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3641,(R Z7084 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5167 u84 84) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1734,Z5661,Z1734,Z1734⟩,⟨Z2740,Z6620,Z2740,Z2740⟩,⟨Z3858,(R Z7322 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5315 u26 26) u90 90) u91 91),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1945 u40 40),Z5878,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u121 Z3045 121),(R Z6802 u108 108),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4238,(R Z7594 u28 28),Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4287 u26 26) u90 90),Z7654,(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z5339 u26 26) u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),Z5984,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3191 62),(R (R Z6835 u88 88) u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4668,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1187,(R Z5429 u91 91),Z1187,Z1187⟩,⟨Z2255,Z6180,Z2255,Z2255⟩,⟨Z3498,(R Z6970 u119 119),Z3498,Z3498⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5063 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1583,Z5544,Z1583,Z1583⟩,⟨(R u121 Z2544 121),Z6468,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3725,(R (R Z7127 u88 88) u119 119),Z3725,Z3725⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5206 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,Z5694,Z1788,Z1788⟩,⟨Z2843,Z6718,Z2843,Z2843⟩,⟨Z3884,(R Z7373 u108 108),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4319 u91 91),(R Z7712 u88 88),(R u1 Z37 1)⟩,⟨Z1050,(R (R Z5358 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6028 u119 119),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6863,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4784 u26 26) u90 90) u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5449 u91 91),Z1358,Z1358⟩,⟨Z2316,Z6248,Z2316,Z2316⟩,⟨Z3534,(R Z7005 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u16 Z547 16),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5596,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2626,(R (R Z6518 u88 88) u108 108),Z2626,Z2626⟩,⟨Z3763,(R Z7184 u108 108),Z3763,Z3763⟩⟩,⟨⟨Z811,(R Z5250 u109 109),Z811,Z811⟩,⟨(R (R Z1844 u40 40) u52 52),Z5732,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z2950 121),Z6740,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4026,(R Z7515 u88 88),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4408,(R (R (R Z7765 u28 28) u108 108) u119 119),(R u65 Z69 65)⟩,⟨Z1082,(R (R Z5378 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6058 u88 88),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4805 u91 91) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1461,(R (R Z5484 u91 91) u109 109),Z1461,Z1461⟩,⟨(R u126 Z2388 126),(R Z6362 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3596,(R Z7052 u119 119),Z3596,Z3596⟩⟩,⟨⟨(R Z596 u108 108),(R Z5127 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2700 116),Z6576,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3806,Z7259,Z3806,Z3806⟩⟩,⟨⟨Z859,(R Z5290 u109 109),Z859,Z859⟩,⟨Z1894,Z5781,Z1894,Z1894⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6766,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4150 u84 84),(R Z7568 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨Z163,Z4510,(R Z7816 u119 119),Z163⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5406 u26 26) u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2188 u108 108),Z6116,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3422,Z6923,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z415 65),Z4848,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,Z5514,Z1499,Z1499⟩,⟨(R u107 Z2444 107),Z6414,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3649,Z7095,Z3649,Z3649⟩⟩,⟨⟨(R u14 Z657 14),(R Z5172 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1749,Z5666,Z1749,Z1749⟩,⟨Z2764,Z6632,Z2764,Z2764⟩,⟨Z3862,(R Z7331 u119 119),Z3862,Z3862⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5320 u26 26) u90 90) u91 91),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1950 u40 40),Z5918,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6809,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R (R Z4259 u26 26) u90 90),Z7605,(R (R Z4259 u26 26) u90 90),(R (R Z4259 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4266 u26 26) u90 90),Z7615,(R u1 Z5 1)⟩,⟨Z926,(R (R (R Z5326 u26 26) u90 90) u91 91),Z926,Z926⟩,⟨Z1957,Z5956,Z1957,Z1957⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6817 u119 119),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z4570,(R (R Z7829 u108 108) u119 119),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5413 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2233 107),Z6134,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,Z6946,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z427 65),Z4862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,Z5520,Z1553,Z1553⟩,⟨(R (R Z2475 u40 40) u64 64),Z6424,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3663,Z7101,Z3663,Z3663⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R (R Z5193 u26 26) u90 90) u91 91),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1756,(R Z5680 u109 109),Z1756,Z1756⟩,⟨(R u62 Z2777 62),(R Z6658 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,(R Z7339 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4292 u26 26) u90 90),(R Z7674 u108 108),(R u65 Z26 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5345 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),Z5994,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z6842 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z289,(R Z4751 u84 84),Z289,Z289⟩,⟨(R Z1206 u56 56),(R Z5436 u91 91),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2260,Z6200,Z2260,Z2260⟩,⟨Z3506,(R (R Z6982 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5069 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z1600 u91 91),(R Z5565 u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2566,Z6484,Z2566,Z2566⟩,⟨Z3737,(R Z7141 u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z5218 u91 91),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R u107 Z1802 107),Z5701,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u57 Z2938 57),Z6724,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3978 u84 84),(R Z7491 u28 28),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4332 u91 91),(R Z7733 u28 28),(R u1 Z42 1)⟩,⟨Z1058,(R (R (R Z5365 u26 26) u90 90) u109 109),Z1058,Z1058⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6034,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3318,Z6871,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4789 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),(R (R Z5456 u91 91) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2351 62),Z6272,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3550,(R Z7018 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z555,(R (R Z5088 u84 84) u91 91),Z555,Z555⟩,⟨(R u1 Z1663 1),Z5606,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R Z6534 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,(R Z7217 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u1 Z830 1),Z5261,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u116 Z1854 116),Z5741,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2955 121),Z6750,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4122 u84 84),(R (R Z7530 u28 28) u119 119),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4464,(R Z7778 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1095,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1095,Z1095⟩,⟨Z2149,Z6070,Z2149,Z2149⟩,⟨Z3359,(R Z6900 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z337 7),(R Z4812 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1472 u30 30),(R Z5494 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2409,Z6376,Z2409,Z2409⟩,⟨Z3614,Z7059,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z605 14),(R Z5136 u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1706,Z5652,Z1706,Z1706⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6600 u119 119),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3830,Z7307,Z3830,Z3830⟩⟩,⟨⟨Z880,Z5298,Z880,Z880⟩,⟨(R Z1921 u109 109),(R Z5831 u109 109),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z3018,Z6793,Z3018,Z3018⟩,⟨(R Z4182 u84 84),(R Z7582 u88 88),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4274 u26 26) u90 90),(R Z7622 u119 119),(R u1 Z13 1)⟩,⟨Z942,(R (R Z5330 u26 26) u90 90),Z942,Z942⟩,⟨(R u104 Z1965 104),Z5964,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6822,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4636 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5419 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u107 Z2237 107) u108 108),Z6144,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3458,(R Z6955 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z436,Z4883,Z436,Z436⟩,⟨Z1563,Z5525,Z1563,Z1563⟩,⟨(R u57 Z2509 57),(R Z6436 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3675,Z7110,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5197 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1761,(R Z5686 u109 109),Z1761,Z1761⟩,⟨(R u62 Z2790 62),(R (R Z6698 u108 108) u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3877,(R Z7353 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4298 u26 26) u90 90),(R (R Z7691 u28 28) u88 88),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5350 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u104 Z2058 104),Z6004,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3228,Z6849,Z3228,Z3228⟩⟩,⟨⟨Z296,(R Z4767 u84 84),Z296,Z296⟩,⟨(R u57 Z1250 57),(R Z5441 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2265 u43 43),Z6212,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨Z3515,(R Z6992 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1604 u91 91),Z5583,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2585,(R Z6498 u88 88),Z2585,Z2585⟩,⟨Z3750,(R Z7151 u119 119),Z3750,Z3750⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),Z5231,(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨(R u57 Z2942 57),Z6731,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3990 u91 91),(R Z7497 u108 108),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4347 u91 91),(R Z7741 u28 28),(R u65 Z62 65)⟩,⟨Z1073,(R (R Z5369 u26 26) u90 90),Z1073,Z1073⟩,⟨(R u57 Z2091 57),Z6046,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3322,Z6885,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4794 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5466 u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2360 62),Z6284,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3577,Z7040,Z3577,Z3577⟩⟩,⟨⟨(R u16 Z564 16),(R (R Z5107 u84 84) u109 109),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u1 Z1675 1),Z5613,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2647 116),(R Z6548 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3787,Z7232,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),Z5267,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z5761 u109 109),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z2959 121),Z6755,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7542 u108 108),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4476,(R Z7795 u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5397 u26 26) u90 90),Z1108,Z1108⟩,⟨Z2162,Z6080,Z2162,Z2162⟩,⟨Z3378,Z6911,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z361 71),Z4836,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1484,(R Z5504 u91 91),Z1484,Z1484⟩,⟨(R Z2426 u43 43),(R Z6400 u119 119),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3620,(R Z7064 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z5142 u84 84),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1726,Z5657,Z1726,Z1726⟩,⟨Z2731,Z6608,Z2731,Z2731⟩,⟨Z3839,Z7313,Z3839,Z3839⟩⟩,⟨⟨Z897,Z5309,Z897,Z897⟩,⟨Z1930,Z5852,Z1930,Z1930⟩,⟨(R u57 Z3029 57),Z6798,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4191 u26 26) u90 90),(R Z7590 u28 28),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7637 u88 88),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R Z5335 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),Z5976,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6831 u88 88),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4649,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5425 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2241 107),Z6160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3472,Z6964,Z3472,Z3472⟩⟩,⟨⟨(R u14 Z453 14),(R Z5059 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1579,Z5531,Z1579,Z1579⟩,⟨(R u121 Z2538 121),(R Z6454 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3710,(R Z7121 u88 88),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5202 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z5691,Z1768,Z1768⟩,⟨Z2838,Z6714,Z2838,Z2838⟩,⟨Z3881,Z7364,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4307 u26 26) u90 90),(R Z7705 u88 88),(R u65 Z34 65)⟩,⟨Z1046,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1046,Z1046⟩,⟨(R u104 Z2067 104),(R Z6016 u108 108),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R Z3233 u64 64),(R Z6859 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4774,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5446 u91 91) u109 109),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2308,(R Z6232 u119 119),Z2308,Z2308⟩,⟨Z3524,(R (R Z6997 u28 28) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2602 116),(R Z6506 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3759,(R (R Z7169 u108 108) u119 119),Z3759,Z3759⟩⟩,⟨⟨(R u16 Z775 16),Z5246,(R u16 Z775 16),(R u16 Z775 16)⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z6737 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4010,(R Z7508 u108 108),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4390 u109 109),(R (R Z7753 u28 28) u119 119),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5375 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6052,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3333,(R Z6890 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z329 71),(R Z4801 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5472 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6356,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3593,Z7045,Z3593,Z3593⟩⟩,⟨⟨Z586,(R (R Z5119 u84 84) u109 109),Z586,Z586⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2694 116),(R (R Z6566 u28 28) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3801,(R Z7250 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z853 65),(R Z5285 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1885,Z5775,Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z6760 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4138 u84 84),Z7549,(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨Z160,Z4494,(R Z7802 u119 119),Z160⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5402 u26 26) u90 90),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2185 u108 108),Z6104,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3386,Z6920,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),Z4842,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,Z5510,Z1496,Z1496⟩,⟨(R u107 Z2434 107),(R Z6410 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3642,Z7087,Z3642,Z3642⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5168 u84 84) u109 109),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨Z2741,(R Z6626 u119 119),Z2741,Z2741⟩,⟨Z3859,Z7325,Z3859,Z3859⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5316 u26 26) u90 90) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1946 u40 40),Z5898,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6805 u119 119),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨Z4248,(R (R Z7596 u28 28) u119 119),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4288 u26 26) u90 90),Z7660,(R u65 Z21 65)⟩,⟨Z971,(R (R Z5340 u26 26) u90 90),Z971,Z971⟩,⟨(R u7 Z1997 7),(R Z5986 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6838 u88 88) u119 119),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z247,Z4702,Z247,Z247⟩,⟨Z1193,(R Z5430 u91 91),Z1193,Z1193⟩,⟨Z2256,Z6184,Z2256,Z2256⟩,⟨Z3500,(R Z6972 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z5065 u84 84) u109 109),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1588,Z5545,Z1588,Z1588⟩,⟨(R u121 Z2550 121),Z6470,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3729,(R Z7128 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5207 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u43 43),Z5696,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2847 u56 56),Z6719,(R Z2847 u56 56),(R Z2847 u56 56)⟩,⟨Z3885,Z7377,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4320 u91 91),(R (R Z7714 u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z1051,(R (R Z5359 u26 26) u90 90),Z1051,Z1051⟩,⟨(R u104 Z2071 104),Z6029,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6865 u108 108),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4785 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1359,(R Z5450 u91 91),Z1359,Z1359⟩,⟨Z2318,(R Z6252 u88 88),Z2318,Z2318⟩,⟨Z3545,Z7009,Z3545,Z3545⟩⟩,⟨⟨Z548,(R (R (R Z5083 u26 26) u84 84) u90 90),Z548,Z548⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5597,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2631,(R (R Z6520 u88 88) u108 108),Z2631,Z2631⟩,⟨Z3775,Z7203,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z814 1),Z5251,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1845 104),Z5734,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z2951 121),Z6741,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4030,(R Z7516 u88 88),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4416,Z7769,(R u65 Z70 65)⟩,⟨Z1083,(R (R Z5380 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6060 u88 88),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),(R Z4806 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1464,(R (R Z5487 u91 91) u109 109),Z1464,Z1464⟩,⟨(R u126 Z2391 126),(R Z6364 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3608,Z7054,Z3608,Z3608⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z5128 u84 84),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R u65 Z1700 65),Z5641,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6580,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3818,(R Z7261 u108 108),Z3818,Z3818⟩⟩,⟨⟨Z864,Z5292,Z864,Z864⟩,⟨Z1895,Z5784,Z1895,Z1895⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6768 u88 88),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4162 u84 84),Z7572,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z164,Z4512,(R Z7819 u108 108),Z164⟩,⟨Z1129,(R (R Z5407 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u107 Z2226 107),Z6120,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3424,Z6924,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z418 65),Z4849,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),Z5515,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u107 Z2446 107),Z6416,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3651,(R Z7096 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5176 u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1750,Z5667,Z1750,Z1750⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z6638 u108 108),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,⟨Z3863,(R Z7332 u88 88),Z3863,Z3863⟩⟩,⟨⟨Z917,(R (R (R Z5321 u26 26) u90 90) u91 91),Z917,Z917⟩,⟨(R u104 Z1951 104),Z5930,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3071,Z6810,Z3071,Z3071⟩,⟨(R (R Z4260 u26 26) u90 90),Z7606,(R (R Z4260 u26 26) u90 90),(R (R Z4260 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4268 u26 26) u90 90),(R Z7617 u119 119),(R u1 Z6 1)⟩,⟨Z935,(R (R Z5327 u26 26) u90 90),Z935,Z935⟩,⟨Z1959,Z5958,Z1959,Z1959⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6818 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z4582,(R Z7831 u119 119),(R Z191 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5414 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2234 107),Z6136,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3443,(R Z6949 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),Z4864,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z5521,Z1554,Z1554⟩,⟨(R u104 Z2482 104),Z6426,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3668,(R Z7103 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5194 u26 26) u90 90),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1758,(R Z5681 u109 109),Z1758,Z1758⟩,⟨(R u62 Z2780 62),(R Z6660 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3874,(R Z7346 u88 88),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4293 u26 26) u90 90),Z7675,(R u65 Z27 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5346 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z5996,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R (R Z6844 u28 28) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z292,(R (R (R Z4752 u26 26) u84 84) u90 90),Z292,Z292⟩,⟨(R Z1207 u56 56),(R Z5437 u91 91),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2261,Z6202,Z2261,Z2261⟩,⟨Z3509,(R Z6985 u88 88),Z3509,Z3509⟩⟩,⟨⟨Z493,(R Z5071 u84 84),Z493,Z493⟩,⟨(R Z1601 u91 91),Z5571,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2581 u52 52),(R Z6492 u119 119),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3738,Z7145,Z3738,Z3738⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z5222,(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨(R u107 Z1805 107),Z5703,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2939 57),Z6725,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3979 u84 84),Z7493,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4340 u91 91) u109 109),(R Z7734 u28 28),(R u1 Z43 1)⟩,⟨Z1067,(R (R Z5366 u26 26) u90 90),Z1067,Z1067⟩,⟨(R u104 Z2078 104),Z6036,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3319,(R Z6878 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4791 u26 26) u90 90) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),(R Z5457 u91 91),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2354 62),(R Z6277 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,(R Z7023 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z5096 u84 84) u91 91),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1666 1),(R Z5609 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2638 u52 52),(R Z6538 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3783,Z7221,Z3783,Z3783⟩⟩,⟨⟨Z833,Z5262,Z833,Z833⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5742,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u121 Z2956 121),Z6751,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4123 u84 84),Z7533,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4467,Z7779,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5393 u26 26) u90 90) u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2151,Z6072,Z2151,Z2151⟩,⟨Z3372,Z6903,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4814,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1475,(R Z5495 u91 91),Z1475,Z1475⟩,⟨Z2415,Z6380,Z2415,Z2415⟩,⟨Z3615,Z7060,Z3615,Z3615⟩⟩,⟨⟨(R u14 Z609 14),(R Z5138 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1712,Z5653,Z1712,Z1712⟩,⟨Z2719,Z6602,Z2719,Z2719⟩,⟨Z3833,Z7308,Z3833,Z3833⟩⟩,⟨⟨(R Z885 u26 26),Z5299,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1922 u109 109),(R Z5833 u109 109),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z3019 57),Z6794,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4183 u84 84),(R (R Z7584 u88 88) u108 108),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4275 u26 26) u90 90),(R (R Z7629 u108 108) u119 119),(R u1 Z14 1)⟩,⟨Z943,(R (R (R Z5332 u26 26) u90 90) u109 109),Z943,Z943⟩,⟨(R Z1975 u118 118),Z5966,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6823,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5421 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6148,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3469,Z6959,Z3469,Z3469⟩⟩,⟨⟨Z440,Z4887,Z440,Z440⟩,⟨Z1566,Z5526,Z1566,Z1566⟩,⟨(R u57 Z2512 57),Z6440,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3677,Z7112,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5198 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1762,Z5687,Z1762,Z1762⟩,⟨(R u62 Z2792 62),(R (R Z6700 u108 108) u119 119),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3878,(R Z7354 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4300 u26 26) u90 90),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u65 Z31 65)⟩,⟨Z1032,(R (R Z5351 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6006,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3229,Z6850,Z3229,Z3229⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4768 u26 26) u90 90),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u57 Z1251 57),(R Z5442 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2267 u43 43),(R Z6218 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3517,(R Z6993 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z518 u43 43),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1605 u91 91),Z5586,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2586 u52 52),(R Z6500 u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3754,(R Z7154 u108 108),Z3754,Z3754⟩⟩,⟨⟨(R u16 (R u14 Z772 14) 16),Z5235,(R u16 (R u14 Z772 14) 16),(R u16 (R u14 Z772 14) 16)⟩,⟨Z1820,Z5711,Z1820,Z1820⟩,⟨(R u57 Z2943 57),Z6732,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3994,(R Z7502 u28 28),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4364 u91 91),(R (R Z7744 u28 28) u108 108),(R u65 Z63 65)⟩,⟨Z1074,(R (R Z5371 u26 26) u90 90),Z1074,Z1074⟩,⟨(R u57 Z2093 57),Z6048,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z6887,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4795 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5467 u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),(R Z6292 u119 119),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3579,Z7041,Z3579,Z3579⟩⟩,⟨⟨Z574,(R Z5110 u84 84),Z574,Z574⟩,⟨(R u1 Z1677 1),Z5615,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2649 116),(R (R Z6554 u28 28) u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3789,(R Z7241 u88 88),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),Z5270,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5768,Z1871,Z1871⟩,⟨(R u121 Z2960 121),Z6756,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7545 u119 119),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4484 u109 109),Z7797,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,(R (R Z5398 u26 26) u90 90),Z1110,Z1110⟩,⟨Z2171,(R Z6086 u108 108),Z2171,Z2171⟩,⟨Z3382,(R Z6913 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4838,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1485,(R Z5505 u91 91),Z1485,Z1485⟩,⟨(R Z2427 u43 43),Z6404,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3632,Z7082,Z3632,Z3632⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z5146 u84 84),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1728,Z5658,Z1728,Z1728⟩,⟨Z2732,(R Z6614 u108 108),Z2732,Z2732⟩,⟨Z3841,Z7314,Z3841,Z3841⟩⟩,⟨⟨Z909,(R (R (R Z5313 u26 26) u90 90) u91 91),Z909,Z909⟩,⟨Z1931,Z5856,Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z6799,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4192 u26 26) u90 90),(R Z7591 u28 28),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4285 u26 26) u90 90),(R (R Z7639 u88 88) u108 108),(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z5336 u26 26) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),Z5978,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6832 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4654,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5426 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R Z6168 u119 119),Z2253,Z2253⟩,⟨Z3477,Z6965,Z3477,Z3477⟩⟩,⟨⟨Z470,(R Z5061 u84 84),Z470,Z470⟩,⟨Z1581,Z5538,Z1581,Z1581⟩,⟨(R u121 Z2541 121),Z6460,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3712,(R Z7122 u88 88),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5203 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,Z5692,Z1771,Z1771⟩,⟨Z2839,Z6715,Z2839,Z2839⟩,⟨Z3882,(R Z7366 u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4308 u26 26) u90 90),(R Z7706 u88 88),Z35⟩,⟨Z1047,(R (R Z5356 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6020,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R Z3234 u64 64),Z6860,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z4777,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1352,(R Z5447 u91 91),Z1352,Z1352⟩,⟨Z2310,Z6240,Z2310,Z2310⟩,⟨Z3525,Z7002,Z3525,Z3525⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1633,Z5592,Z1633,Z1633⟩,⟨(R Z2611 u118 118),(R Z6508 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3760,Z7181,Z3760,Z3760⟩⟩,⟨⟨(R u16 Z777 16),Z5247,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5716,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2948 57),(R Z6738 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4018 u109 109),(R (R Z7512 u28 28) u88 88),(R Z4018 u109 109),(R Z4018 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4392 u109 109),(R (R Z7755 u28 28) u108 108),(R u65 Z67 65)⟩,⟨Z1079,(R (R Z5376 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z330 71),(R Z4802 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,(R (R Z5482 u91 91) u109 109),Z1447,Z1447⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6358 u88 88),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3594,Z7047,Z3594,Z3594⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5121 u84 84),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R u65 Z1694 65),Z5636,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6568 u28 28) u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3803,(R Z7251 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z854 65),(R Z5287 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨(R u121 Z2964 121),(R Z6763 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4142 u84 84),(R Z7551 u119 119),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨Z161,Z4496,(R Z7812 u108 108),Z161⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5403 u26 26) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2186 u108 108),Z6108,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3388,(R Z6921 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),Z4845,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,Z5511,Z1497,Z1497⟩,⟨Z2435,(R Z6411 u28 28),Z2435,Z2435⟩,⟨Z3645,Z7089,Z3645,Z3645⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R Z5170 u84 84) u109 109),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1743,(R Z5664 u109 109),Z1743,Z1743⟩,⟨Z2743,(R Z6628 u119 119),Z2743,Z2743⟩,⟨Z3860,Z7326,Z3860,Z3860⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5317 u26 26) u90 90) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1948 u40 40),Z5902,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u121 Z3055 121),(R Z6807 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R (R Z4255 u26 26) u90 90) u91 91),Z7599,(R (R (R Z4255 u26 26) u90 90) u91 91),(R (R (R Z4255 u26 26) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4289 u26 26) u90 90),(R Z7663 u108 108),(R u65 Z22 65)⟩,⟨Z973,(R (R Z5341 u26 26) u90 90),Z973,Z973⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5988 u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3198 126),(R Z6839 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z267 14),Z4704,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1199,(R Z5431 u91 91),Z1199,Z1199⟩,⟨Z2257,Z6188,Z2257,Z2257⟩,⟨Z3501,Z6975,Z3501,Z3501⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5066 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1589,Z5550,Z1589,Z1589⟩,⟨(R u121 Z2551 121),Z6472,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3732,(R Z7131 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z748 71),(R Z5210 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),Z5697,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2848 u56 56),(R Z6720 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3886,(R Z7379 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4322 u91 91),(R Z7715 u88 88),(R u1 Z39 1)⟩,⟨Z1053,(R (R Z5361 u26 26) u90 90),Z1053,Z1053⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6030,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R Z3260 u128 128),Z6866,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4786 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1360,(R Z5452 u91 91),Z1360,Z1360⟩,⟨Z2319,Z6260,Z2319,Z2319⟩,⟨Z3546,Z7010,Z3546,Z3546⟩⟩,⟨⟨Z550,(R (R (R Z5084 u26 26) u84 84) u90 90),Z550,Z550⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5598,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2632,(R Z6524 u88 88),Z2632,Z2632⟩,⟨Z3776,(R Z7204 u88 88),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z817 1),Z5252,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1847 116),Z5736,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2952 121),Z6742,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4042,(R (R Z7518 u88 88) u108 108),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4418,Z7770,(R u65 Z71 65)⟩,⟨Z1088,(R (R Z5381 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2136,(R Z6061 u28 28),Z2136,Z2136⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z334,(R Z4807 u91 91),Z334,Z334⟩,⟨(R Z1469 u30 30),(R Z5488 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2396 u78 78) u109 109),Z6366,(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3609,Z7055,Z3609,Z3609⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5130 u84 84) u109 109),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),Z5642,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6586 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3823,Z7265,Z3823,Z3823⟩⟩,⟨⟨Z865,Z5293,Z865,Z865⟩,⟨Z1897,Z5788,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6772,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4170 u84 84),(R (R Z7578 u28 28) u88 88),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨Z166,Z4548,Z7820,Z166⟩,⟨(R u7 Z1132 7),(R (R Z5408 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2228 107),Z6124,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3425,Z6925,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),(R Z4851 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),Z5516,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2451 u109 109),Z6418,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3653,(R Z7097 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u16 (R u14 Z667 14) 16),(R Z5182 u84 84),(R u16 (R u14 Z667 14) 16),(R u16 (R u14 Z667 14) 16)⟩,⟨Z1752,Z5668,Z1752,Z1752⟩,⟨(R (R Z2767 u118 118) u119 119),Z6644,(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,⟨Z3864,(R Z7333 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z919,(R (R (R Z5322 u26 26) u90 90) u91 91),Z919,Z919⟩,⟨(R u104 Z1952 104),Z5942,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6811,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4262 u26 26) u90 90),(R Z7608 u108 108),(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4271 u26 26) u90 90),(R Z7619 u108 108),(R u1 Z7 1)⟩,⟨Z938,(R (R Z5328 u26 26) u90 90),Z938,Z938⟩,⟨(R u104 Z1961 104),Z5960,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3124,(R Z6819 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R Z192 u84 84),Z4588,(R Z7837 u108 108),(R Z192 u84 84)⟩,⟨(R u7 Z1143 7),(R (R Z5417 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2235 107),Z6138,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3446,Z6951,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),Z4866,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,Z5522,Z1557,Z1557⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z6428,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3670,(R Z7106 u119 119),Z3670,Z3670⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5195 u26 26) u90 90),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1759,(R Z5683 u109 109),Z1759,Z1759⟩,⟨(R u62 Z2781 62),Z6664,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,(R Z7347 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4294 u26 26) u90 90),(R (R Z7688 u28 28) u88 88),(R u65 Z28 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5347 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u71 Z2021 71),Z5998,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R Z6847 u28 28) u119 119),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4764 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1235,(R Z5438 u91 91),Z1235,Z1235⟩,⟨Z2262,Z6206,Z2262,Z2262⟩,⟨Z3510,(R Z6986 u88 88),Z3510,Z3510⟩⟩,⟨⟨Z514,(R Z5072 u84 84),Z514,Z514⟩,⟨(R Z1602 u91 91),Z5576,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2582 u52 52),(R (R Z6494 u28 28) u88 88),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3739,Z7146,Z3739,Z3739⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z5223,(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R u107 Z1808 107),Z5707,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z2940 57),(R Z6727 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3986 u26 26) u90 90),Z7494,(R (R Z3986 u26 26) u90 90),(R (R Z3986 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4342 u91 91),(R Z7735 u28 28),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5367 u26 26) u90 90),Z1070,Z1070⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z3320,(R (R Z6880 u108 108) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4792 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1366 u28 28),(R Z5458 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2356 62),(R Z6278 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,(R Z7026 u119 119),Z3574,Z3574⟩⟩,⟨⟨(R u16 Z559 16),(R (R Z5097 u84 84) u91 91),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u1 Z1672 1),Z5610,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),(R Z6542 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,(R Z7223 u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u65 Z840 65),Z5264,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1857 104),Z5746,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2957 121),(R Z6753 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4124 u84 84),Z7539,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4468,(R Z7783 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2157,Z6074,Z2157,Z2157⟩,⟨Z3373,Z6905,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),Z4822,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1476,(R Z5498 u91 91),Z1476,Z1476⟩,⟨Z2417,(R Z6386 u108 108),Z2417,Z2417⟩,⟨Z3616,Z7061,Z3616,Z3616⟩⟩,⟨⟨Z615,(R (R Z5140 u84 84) u109 109),Z615,Z615⟩,⟨Z1723,(R Z5655 u109 109),Z1723,Z1723⟩,⟨Z2722,Z6604,Z2722,Z2722⟩,⟨Z3835,(R Z7309 u88 88),Z3835,Z3835⟩⟩,⟨⟨Z887,Z5301,Z887,Z887⟩,⟨(R Z1923 u109 109),(R Z5834 u109 109),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z3020 57),(R Z6795 u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4184 u84 84),(R Z7588 u28 28),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4276 u26 26) u90 90),(R (R Z7633 u28 28) u88 88),(R u1 Z15 1)⟩,⟨Z956,(R (R Z5333 u26 26) u90 90),Z956,Z956⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6825 u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4647 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5423 u91 91) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z6154 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3470,(R Z6961 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u14 Z441 14),Z4899,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1574,Z5528,Z1574,Z1574⟩,⟨(R u57 Z2518 57),(R Z6448 u119 119),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3707,(R Z7114 u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1764,Z5688,Z1764,Z1764⟩,⟨Z2836,(R Z6708 u119 119),Z2836,Z2836⟩,⟨Z3879,(R Z7356 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4305 u26 26) u90 90),(R Z7698 u88 88),(R u65 Z32 65)⟩,⟨Z1038,(R (R Z5352 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6008,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3231,(R Z6852 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R Z298 u78 78),Z4772,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u121 Z1279 121),(R Z5443 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2299,(R Z6220 u108 108),Z2299,Z2299⟩,⟨Z3519,(R Z6994 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u116 Z2589 116),(R Z6502 u88 88),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3756,(R Z7159 u108 108),Z3756,Z3756⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),Z5236,(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1822,Z5712,Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z6734,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4002,Z7505,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4368 u91 91),(R (R Z7747 u28 28) u119 119),(R u65 Z64 65)⟩,⟨Z1075,(R (R Z5372 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u57 Z2100 57),Z6049,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4797 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5468 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6350,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z575,(R Z5111 u84 84),Z575,Z575⟩,⟨(R u1 Z1678 1),Z5616,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2665 u119 119),(R (R Z6556 u28 28) u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3791,(R Z7242 u88 88),Z3791,Z3791⟩⟩,⟨⟨(R u65 Z849 65),Z5272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R u121 Z2961 121),Z6757,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4131 u84 84) u91 91),Z7546,(R (R Z4131 u84 84) u91 91),(R (R Z4131 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4486,(R Z7799 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R Z5399 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2180,Z6092,Z2180,Z2180⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4839,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1487,(R Z5508 u91 91),Z1487,Z1487⟩,⟨(R u107 Z2432 107),(R Z6406 u88 88),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3635,Z7083,Z3635,Z3635⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z5151 u84 84),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1729,Z5659,Z1729,Z1729⟩,⟨Z2735,(R Z6616 u108 108),Z2735,Z2735⟩,⟨Z3854,(R Z7316 u108 108),Z3854,Z3854⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5314 u26 26) u90 90) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,Z5858,Z1934,Z1934⟩,⟨(R u57 Z3033 57),Z6800,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4224 u109 109),(R (R Z7593 u28 28) u108 108),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4286 u26 26) u90 90),(R Z7646 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z5338 u26 26) u90 90),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z5980,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R Z6833 u88 88),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4666,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5427 u91 91),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2254,Z6172,Z2254,Z2254⟩,⟨Z3489,(R Z6967 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z481,(R Z5062 u84 84),Z481,Z481⟩,⟨Z1582,(R Z5543 u109 109),Z1582,Z1582⟩,⟨(R u121 Z2542 121),Z6464,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3713,(R (R Z7124 u88 88) u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5204 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),Z5693,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2842,Z6717,Z2842,Z2842⟩,⟨Z3883,Z7370,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4311 u26 26) u90 90),(R (R Z7708 u88 88) u108 108),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5357 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u104 Z2069 104),(R Z6026 u119 119),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R Z3235 u64 64),(R Z6862 u119 119),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4782,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1353,(R Z5448 u91 91),Z1353,Z1353⟩,⟨Z2313,Z6244,Z2313,Z2313⟩,⟨Z3531,Z7003,Z3531,Z3531⟩⟩,⟨⟨Z546,(R (R (R Z5081 u26 26) u84 84) u90 90),Z546,Z546⟩,⟨(R (R Z1654 u88 88) u128 128),Z5593,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2613,(R Z6512 u88 88),Z2613,Z2613⟩,⟨Z3762,Z7182,Z3762,Z3762⟩⟩,⟨⟨(R u16 Z783 16),Z5248,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5730 u109 109),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u121 Z2949 121),Z6739,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4022,(R Z7514 u88 88),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R (R Z7758 u28 28) u119 119),(R u65 Z68 65)⟩,⟨Z1080,(R (R Z5377 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u121 Z2119 121),(R Z6057 u88 88),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z6892,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),(R Z4803 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1459,(R (R Z5483 u91 91) u109 109),Z1459,Z1459⟩,⟨(R u126 Z2386 126),(R Z6360 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3595,(R Z7049 u108 108),Z3595,Z3595⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5125 u84 84),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R u65 Z1695 65),Z5637,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6572,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3805,(R (R Z7253 u28 28) u108 108),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z856 65),(R Z5288 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,Z5778,Z1893,Z1893⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6765,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4146 u84 84),(R (R Z7563 u108 108) u119 119),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨Z162,Z4508,(R (R Z7814 u108 108) u119 119),Z162⟩,⟨(R Z1127 u118 118),(R (R Z5404 u26 26) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2187,Z6114,Z2187,Z2187⟩,⟨Z3390,(R Z6922 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),Z4847,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,(R Z5513 u109 109),Z1498,Z1498⟩,⟨Z2437,(R Z6412 u28 28),Z2437,Z2437⟩,⟨Z3647,(R Z7091 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R Z5171 u84 84) u109 109),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1746,Z5665,Z1746,Z1746⟩,⟨Z2744,Z6630,Z2744,Z2744⟩,⟨Z3861,(R Z7328 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z5319 u26 26) u90 90) u91 91) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1949,(R Z5910 u88 88),Z1949,Z1949⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩,⟨(R (R (R Z4256 u26 26) u90 90) u91 91),(R Z7601 u108 108),(R (R (R Z4256 u26 26) u90 90) u91 91),(R (R (R Z4256 u26 26) u90 90) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4290 u26 26) u90 90),Z7667,(R u65 Z23 65)⟩,⟨Z976,(R (R Z5342 u26 26) u90 90),Z976,Z976⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5990 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3199 126),(R Z6840 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z270,Z4716,Z270,Z270⟩,⟨Z1203,(R Z5433 u91 91),Z1203,Z1203⟩,⟨Z2258,(R Z6192 u88 88),Z2258,Z2258⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R Z490 u90 90),(R Z5067 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1594,(R Z5561 u109 109),Z1594,Z1594⟩,⟨Z2556,(R Z6478 u108 108),Z2556,Z2556⟩,⟨Z3733,(R (R Z7133 u28 28) u108 108),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z749 71),(R Z5211 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),Z5698,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2849 u56 56),(R Z6721 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3895,(R Z7384 u108 108),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4324 u91 91),(R (R Z7717 u88 88) u119 119),(R u1 Z40 1)⟩,⟨Z1054,(R (R Z5362 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6031,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6868 u119 119),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4787 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),(R Z5453 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2320,Z6264,Z2320,Z2320⟩,⟨Z3547,(R Z7012 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R u16 Z551 16),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5601,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R Z2634 u52 52),(R (R Z6530 u88 88) u119 119),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,Z7207,Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),Z5254,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5738,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z2953 121),(R Z6744 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4046,(R Z7523 u28 28),Z4046,Z4046⟩⟩⟩,⟨⟨⟨Z88,Z4420,(R Z7772 u108 108),Z88⟩,⟨Z1089,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1089,Z1089⟩,⟨Z2140,(R Z6062 u28 28),Z2140,Z2140⟩,⟨Z3355,(R Z6897 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z335 7),(R Z4808 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1470 u30 30),(R Z5489 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,⟨Z3610,(R Z7057 u88 88),Z3610,Z3610⟩⟩,⟨⟨Z599,(R Z5132 u84 84),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5646,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2706 116),(R Z6588 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3824,(R Z7268 u108 108),Z3824,Z3824⟩⟩,⟨⟨Z876,Z5294,Z876,Z876⟩,⟨Z1903,(R Z5826 u109 109),Z1903,Z1903⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6773,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4174 u84 84),(R Z7580 u88 88),(R Z4174 u84 84),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4560 u109 109),(R Z7822 u119 119),(R Z188 u84 84)⟩,⟨(R u7 Z1135 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2230 107),(R Z6128 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3427,Z6926,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),Z4857,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5517,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2454,Z6420,Z2454,Z2454⟩,⟨Z3656,Z7099,Z3656,Z3656⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5188 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1753,Z5670,Z1753,Z1753⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z6650 u119 119),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,⟨Z3866,Z7336,Z3866,Z3866⟩⟩,⟨⟨Z922,(R (R (R Z5323 u26 26) u90 90) u91 91),Z922,Z922⟩,⟨(R u104 Z1954 104),(R Z5950 u119 119),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6812,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4263 u26 26) u90 90),Z7612,(R (R Z4263 u26 26) u90 90),(R (R Z4263 u26 26) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34218 ok34218)
