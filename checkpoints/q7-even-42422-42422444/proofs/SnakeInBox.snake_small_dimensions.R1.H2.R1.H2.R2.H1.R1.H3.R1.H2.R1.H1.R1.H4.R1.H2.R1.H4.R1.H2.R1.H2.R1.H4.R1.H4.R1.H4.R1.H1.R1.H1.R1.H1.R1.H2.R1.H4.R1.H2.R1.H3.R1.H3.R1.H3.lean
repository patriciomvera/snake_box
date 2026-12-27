import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s42148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 8781532981377116962864) (lf 57349)) (node (lf 12819112095) (lf 1053967666190827620) (lf 12819112095) (lf 12819112095)) (node (lf 106115288670369) (lf 1144040757645852744) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 8781442887394336833544) (lf 15504023779) (lf 15504023779))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239724216359) (lf 9150593950447406153752) (lf 30239724216359) (lf 30239724216359)) (node (lf 14698504387) (lf 1103496267310956556) (lf 14698504387) (lf 14698504387)) (node (lf 130857656139978) (lf 828753600296828940) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 9371765739143089799212) (lf 7449468971) (lf 7449468971)) (node (lf 5570600981) (lf 1103512761730449446) (lf 5570600981) (lf 5570600981)) (node (lf 1108019663920054450) (lf 7305703369191469744150) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945329673) (lf 139646432870411) (lf 48929945329673) (lf 48929945329673)) (node (lf 100617327796375) (lf 1144039658134208564) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7453151213295266594824) (lf 6510321755) (lf 6510321755)) (node (lf 17249018049) (lf 828755800930730020) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597573) (lf 3244337) (lf 972886383511928902) (lf 1597573)) (node (lf 10625756967207516225552) (lf 774702701744554008) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13356277955) (lf 9371999951612480929882) (lf 13356277955) (lf 13356277955)) (node (lf 13134568224772871192612) (lf 7453367386077380771848) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 1663115) (lf 3391845) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652230) (lf 105557411659816) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 1103503964429336596) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 7231799298206673846292) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 1026904284635267079) (lf 1812127763) (lf 1812127763)) (node (lf 26941189365801) (lf 9150566939844758159404) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577667271) (lf 134703731900490) (lf 16577667271) (lf 16577667271)) (node (lf 2023655) (lf 7674755344256643710998) (lf 2023655) (lf 2023655))) (node (node (lf 119307817394325) (lf 1008911876090232843) (lf 119307817394325) (lf 119307817394325)) (node (lf 136351858475160) (lf 8634058111277509328950) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862875) (lf 6125012661583527231496) (lf 140202833862875) (lf 140202833862875)) (node (lf 3547567) (lf 7969930278730879074340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 8781623064364780814404) (lf 4630585349)) (node (lf 2617548835) (lf 9150359763266782461976) (lf 2617548835) (lf 2617548835)) (node (lf 15369543813) (lf 9372063008604333998182) (lf 15369543813) (lf 15369543813)) (node (lf 16040911075) (lf 8781623031379431981064) (lf 16040911075) (lf 16040911075))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 123151745351720) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714443) (lf 1103492969715548186) (lf 16040714443) (lf 16040714443)) (node (lf 2105583) (lf 7305676346494193844244) (lf 2105583) (lf 2105583))) (node (node (lf 3556941829) (lf 123154362794024) (lf 3556941829) (lf 3556941829)) (node (lf 1466419) (lf 9372062976718496792620) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1103496271203270726) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 828753601639006240) (lf 1007707) (lf 1007707))) (node (node (lf 10404368998033136959498) (lf 126450682888203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956063) (lf 1008911876090298432) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018385) (lf 7453205256490795139080) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 8412580072309605793816) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1103490769484300296) (lf 48933703852103) (lf 48933703852103)) (node (lf 2040037) (lf 8191020978444014092300) (lf 2040037) (lf 2040037))) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 1117021358502264872) (lf 97318390292645) (lf 97318390292645)) (node (lf 1843409) (lf 1103489671851704356) (lf 1843409) (lf 1843409)) (node (lf 1007699) (lf 8191291198819703324692) (lf 1007699) (lf 1007699))) (node (node (lf 100615985504407) (lf 1035922479140667403) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680279) (lf 128649974579252) (lf 34638307680279) (lf 34638307680279)) (node (lf 52233044189211) (lf 6493884492663606050824) (lf 52233044189211) (lf 52233044189211)) (node (lf 141304358756543) (lf 7231979448788838760480) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10738679948) (lf 1117012562409111563) (lf 10738679948) (lf 10738679948)) (node (lf 17114325167) (lf 9371999937318829768768) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490593) (lf 7674593206973476683784) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162395) (lf 828759099868315690) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548869) (lf 3522857) (lf 7969930285327948841008) (lf 548869)) (node (lf 14966579355) (lf 1117018061242564708) (lf 14966579355) (lf 14966579355)) (node (lf 869299194036617376) (lf 8412724223781565628506) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772475619) (lf 909828288926007304) (lf 15772475619) (lf 15772475619))) (node (node (lf 684626317392527492) (lf 3539291) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540203047) (lf 9150638986443679940632) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314768067) (lf 1103464382010146836) (lf 129207314768067) (lf 129207314768067)) (node (lf 1071985919098699946) (lf 828755799320117260) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 9060286475) (lf 11879456909) (lf 11879456909)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 6241689621) (lf 1103512761998884906) (lf 6241689621) (lf 6241689621)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954929301) (lf 1008906381149601846) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 1117021358502264884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034767) (lf 8781316786604770230280) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162371) (lf 7674638258362913259556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3424565) (lf 972888582535184458) (lf 1597575)) (node (lf 12953329823) (lf 981868287690604568) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 9371972933313251541088) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 8781532959386884407304) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887652990688889487364) (lf 3539301) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26940786663433) (lf 125351036878888) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1103473178237517846) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 8191029990041315360788) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 8634085127377715462188) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005335) (lf 134706147819630) (lf 14967005335) (lf 14967005335)) (node (lf 206716307161176) (lf 7305631313796454940698) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 101715631349897) (lf 1053947873035026443) (lf 101715631349897) (lf 101715631349897)) (node (lf 12819259547) (lf 8634085132875273601078) (lf 12819259547) (lf 12819259547)) (node (lf 15101321375) (lf 7674539163777948139528) (lf 15101321375) (lf 15101321375)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8191327257303536304202) (lf 2483200005)) (node (lf 3422871587) (lf 981868287690702872) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 1103463281693196296) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040911047) (lf 5903624713299868942348) (lf 16040911047) (lf 16040911047))) (node (node (lf 385055) (lf 3359091) (lf 385055) (lf 385055)) (node (lf 15771984035) (lf 139646433034280) (lf 15771984035) (lf 15771984035)) (node (lf 8781650092566125297862) (lf 134702523744288) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 936849887495585812) (lf 17248936113) (lf 17248936113))) (node (node (lf 83572884127876) (lf 136348502523944) (lf 83572884127876) (lf 83572884127876)) (node (lf 1499315) (lf 1008906378532012084) (lf 1499315) (lf 1499315)) (node (lf 8120901705) (lf 1103496271471706186) (lf 8120901705) (lf 8120901705)) (node (lf 208915397443676) (lf 7969741125347505913888) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 14698143899) (lf 139647037456456) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719070564040734) (lf 8412697187890150195264) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332555735073) (lf 8781370829800298774536) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178773) (lf 7674728331454972461094) (lf 3178773) (lf 3178773)))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 1026904284635660312) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 1103503963624030216) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930565173323) (lf 7969669056758351577100) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 981879282806980652) (lf 96768634470564) (lf 96768634470564)) (node (lf 1728595) (lf 1103503965503078436) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 12282159251) (lf 105557411659787) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 1026940568519524404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 7674476113383164837896) (lf 50033349713947) (lf 50033349713947)) (node (lf 140203773386943) (lf 8191237162221244547104) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846491) (lf 1035951068658057312) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588483047582) (lf 1035947767908483144) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1153045214564909264) (lf 6494019600652427411464) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293467) (lf 7969885246033140170794) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 972881985465417790) (lf 286739)) (node (lf 8191210140627843104918) (lf 1053968763756265483) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027619828400288) (lf 9371954915616207143002) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442787) (lf 1071957875511640072) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 864785690750451752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 1103478675661520916) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999))) (node (node (lf 14026940553) (lf 83565568262155) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 1026915279751938092) (lf 11745452199) (lf 11745452199)) (node (lf 1531274456344330260) (lf 1103492971191943216) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 8523800631) (lf 7674701301061115166742) (lf 8523800631) (lf 8523800631))) (node (node (lf 88520954929289) (lf 1035927976698888203) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 8633941017687197483062) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451407) (lf 6493929528659879837704) (lf 69825364451407) (lf 69825364451407)) (node (lf 3252619) (lf 972878685588357156) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3359031) (lf 7305793463174249873470) (lf 1335443)) (node (lf 12953329817) (lf 1116976278524985368) (lf 12953329817) (lf 12953329817)) (node (lf 15235375299) (lf 9371999954911015813216) (lf 15235375299) (lf 15235375299)) (node (lf 61029808365639) (lf 8191246156226359771144) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11611021453) (lf 3359083) (lf 11611021453) (lf 11611021453)) (node (lf 1333091880732491784) (lf 864791188308672552) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 1103490770423824406) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 7305631310497920057364) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 94560953106443) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 8634103141776224976940) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716375) (lf 1103500668712976446) (lf 16577716375) (lf 16577716375)) (node (lf 16712130777) (lf 7305793443383040573466) (lf 16712130777) (lf 16712130777))) (node (node (lf 6789122479188201341064) (lf 119855827861576) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12752142490) (lf 9150611981338590085174) (lf 12752142490) (lf 12752142490)) (node (lf 17114587355) (lf 6051252706886319079432) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 7969786164642314584102) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 1053925882802372632) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347334) (lf 1103472077786349576) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15503777959) (lf 6493920523659648335884) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187979) (lf 3506547) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 1117012562409111592) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502259728) (lf 1103500666699710496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1712305) (lf 7674728321559367811092) (lf 1712305) (lf 1712305))) (node (node (lf 84022336846697872777953286) (lf 94561490010119) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466515) (lf 1116992771199516724) (lf 1466515) (lf 1466515)) (node (lf 53332287234073) (lf 1103503968455868496) (lf 53332287234073) (lf 53332287234073)) (node (lf 69826975227999) (lf 7305703374689027883040) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14698143899) (lf 1026940568519524363) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 8412724209487914467392) (lf 17114341567) (lf 17114341567)) (node (lf 12986944728738600452128) (lf 7674584199774221926408) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 94569074278532) (lf 1143997876692123672) (lf 94569074278532) (lf 94569074278532)) (node (lf 12101460473106039078920) (lf 1103469879031496716) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 109412288176133265261609002) (lf 6125039685380314759180) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 96768634421388) (lf 1053936877918650412) (lf 96768634421388) (lf 96768634421388)) (node (lf 6107586627) (lf 134702523793446) (lf 6107586627) (lf 6107586627)) (node (lf 2007251) (lf 7305649325995941199894) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 125351036878855) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107957927) (lf 1144034160575987764) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584816600607743361050) (lf 5682263782215928414216) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708313116862) (lf 7969885240535582031904) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 2080595991) (lf 1053965465221333003) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1026943867054456904) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 8191120055436793167880) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244321) (lf 972878686393663536) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 999906881764573252) (lf 1106053)) (node (lf 53330676293649) (lf 1117021359509012586) (lf 53330676293649) (lf 53330676293649)) (node (lf 6644342851) (lf 9371972930014716657754) (lf 6644342851) (lf 6644342851)) (node (lf 59930162274341) (lf 7674701293364533772296) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 614411) (lf 3514795) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 1053936877918584872) (lf 127005875364007) (lf 127005875364007)) (node (lf 13960298636) (lf 1103490770289606676) (lf 13960298636) (lf 13960298636)) (node (lf 69826438291503) (lf 7969885229540465754124) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7674638256168252833928) (lf 83571943997464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 14564352151) (lf 1103512762401538096) (lf 14564352151) (lf 14564352151)) (node (lf 16712130743) (lf 7453376400973216923670) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280507017) (lf 105557948628999) (lf 119307280507017) (lf 119307280507017)) (node (lf 136902151184537) (lf 1116992771199664182) (lf 136902151184537) (lf 136902151184537)) (node (lf 12913288357932668928030) (lf 7674521149379438624776) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3350935) (lf 7453376408669798318116) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3244351) (lf 7969885260326791331908) (lf 1089541)) (node (lf 15101075617) (lf 8043555118842196099096) (lf 15101075617) (lf 15101075617)) (node (lf 6778593349) (lf 9371999957110039068772) (lf 6778593349) (lf 6778593349)) (node (lf 65427854647335) (lf 8191264170624869285896) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155205) (lf 3506539) (lf 1155205) (lf 1155205)) (node (lf 90068884478223274941366282) (lf 1116992771199516712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966989007) (lf 1103512760656707606) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 828753600833699860) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 100059182333963) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568621060246) (lf 1103500669115629636) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16711884985) (lf 7305649331493499338784) (lf 16711884985) (lf 16711884985))) (node (node (lf 7969822190145161576584) (lf 123151745351691) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 9150639002936354357302) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 828750301493461000) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293453) (lf 909828290939273254) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 15235080355) (lf 8412535036313332006936) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 134702523547656) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870067985174806694) (lf 7305577262904345001996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (node (lf 11068262641749675245580) (lf 1117015860944044072) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1513262256791027728) (lf 1103475378200330276) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974947) (lf 8191246162823429537812) (lf 974947) (lf 974947))) (node (node (lf 10256632915856606773254) (lf 94567060275244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1387137825643986964) (lf 1053947873035026484) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711884953) (lf 1103512765488545886) (lf 16711884953) (lf 16711884953)) (node (lf 14093884496544902398014) (lf 936849888300892192) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10403094669) (lf 1035947770391609434) (lf 10403094669) (lf 10403094669)) (node (lf 140200686117023) (lf 9150611986836148224064) (lf 140200686117023) (lf 140200686117023)) (node (lf 141302345490649) (lf 7010510420318724866056) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326231) (lf 7969930279830390702118) (lf 3326231) (lf 3326231)))) (node (node (node (lf 40133852274697) (lf 3473749) (lf 40133852274697) (lf 40133852274697)) (node (lf 1026915284114751620) (lf 9371927857734559154200) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385788735498) (lf 1103478675124649996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411962059) (lf 7674566187574735667212) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 8264961094718503436332) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1103492970520854566) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 128651921014836) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505339063) (lf 1117015860944044084) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 828743704423596040) (lf 122060489244874) (lf 122060489244874)) (node (lf 17249067233) (lf 7231871364596804927524) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375596055) (lf 1144037459715145824) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 1144037459110920264) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806339) (lf 7305703361494888349704) (lf 6778806339) (lf 6778806339)) (node (lf 3162407) (lf 7453367408067613327408) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 7674737344151785357360) (lf 90117)) (node (lf 14966595743) (lf 1053967664244621323) (lf 14966595743) (lf 14966595743)) (node (lf 141300197695665) (lf 1117021358502264904) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 855785093397463048) (lf 15772459235) (lf 15772459235))) (node (node (lf 79791760605864921497911300) (lf 3440987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 8634103130781108699160) (lf 56628540153895) (lf 56628540153895)) (node (lf 15772246211) (lf 1103500665357533196) (lf 15772246211) (lf 15772246211)) (node (lf 130857656139946) (lf 7231871351402665394188) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5436219409) (lf 83571943604235) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 6241853509) (lf 134702523826218) (lf 6241853509) (lf 6241853509)) (node (lf 2040053) (lf 7674638250666331865110) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 864791188308672523) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015642742935) (lf 1053968763756265524) (lf 105015642742935) (lf 105015642742935)) (node (lf 761947) (lf 7674512142180183867400) (lf 761947) (lf 761947)) (node (lf 2105569) (lf 828759099465662500) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1138823) (lf 3309873) (lf 999907981276201030) (lf 1138823)) (node (lf 87046201075363972919787536) (lf 83566373699608) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13624713411) (lf 9372063002007264231514) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750348836) (lf 7674728314962298044424) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 1155085) (lf 3424613) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 4832264232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1103512760522489876) (lf 5436465223) (lf 5436465223)) (node (lf 110621361574202983892762670) (lf 7305586274501646270484) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 3422740499) (lf 1026904286984699928) (lf 3422740499) (lf 3422740499)) (node (lf 35737416622125) (lf 9371927868729675431980) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564253847) (lf 134704134553680) (lf 14564253847) (lf 14564253847)) (node (lf 16577781943) (lf 7969930271034297679894) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094446217) (lf 1026926274868150279) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120780440) (lf 9150566945342316298294) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025195679) (lf 7231817306008113594376) (lf 123710025195679) (lf 123710025195679)) (node (lf 3383707) (lf 8191291207615796346916) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 7969930297422576746566) (lf 1409392645)) (node (lf 2885984291) (lf 819738698689445912) (lf 2885984291) (lf 2885984291)) (node (lf 125357547602052) (lf 9372063010803357253738) (lf 125357547602052) (lf 125357547602052)) (node (lf 15504007367) (lf 8781650052977196253192) (lf 15504007367) (lf 15504007367))) (node (node (lf 385035) (lf 3309935) (lf 385035) (lf 385035)) (node (lf 15772000427) (lf 125351037042728) (lf 15772000427) (lf 15772000427)) (node (lf 14966972615) (lf 1103472079396962336) (lf 14966972615) (lf 14966972615)) (node (lf 1958097) (lf 7305703368091958116372) (lf 1958097) (lf 1958097))) (node (node (lf 10182836929063844724740) (lf 125353386082344) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3691421747) (lf 864791188308672564) (lf 3691421747) (lf 3691421747)) (node (lf 6510288969) (lf 1103500669249847366) (lf 6510288969) (lf 6510288969)) (node (lf 1007725) (lf 7231871362397781671968) (lf 1007725) (lf 1007725))) (node (node (lf 10404368998033136959498) (lf 128651921014856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823216672815) (lf 1026926274868215872) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 7674566185375712411656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260687) (lf 7305766428382346068006) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3293515) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 8633941001194523066392) (lf 29140078338083) (lf 29140078338083)) (node (lf 44535120453641) (lf 1103492968507588616) (lf 44535120453641) (lf 44535120453641)) (node (lf 16644882660) (lf 8781316788803793485836) (lf 16644882660) (lf 16644882660))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 819749693805723692) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 1103490771363348516) (lf 15101206673) (lf 15101206673)) (node (lf 1007667) (lf 8781587009179482718228) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 1116987273641295883) (lf 10671562903) (lf 10671562903)) (node (lf 30239992635415) (lf 136347495497780) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 828739306377019400) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388959) (lf 7305766425083811184672) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10335977612) (lf 1117012563684425818) (lf 10335977612) (lf 10335977612)) (node (lf 17114325151) (lf 9372062987713613070400) (lf 17114325151) (lf 17114325151)) (node (lf 141302345441489) (lf 7969741112153366380552) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195163) (lf 882806693443436586) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 8191327243009885143088) (lf 155659)) (node (lf 12819095703) (lf 1144039658134208519) (lf 12819095703) (lf 12819095703)) (node (lf 1153027620231119024) (lf 8486511200076538052698) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007363) (lf 936849886690279432) (lf 15504007363) (lf 15504007363))) (node (node (lf 79174032212100) (lf 3162463) (lf 79174032212100) (lf 79174032212100)) (node (lf 88858040197222780681601030) (lf 9371999915328597213208) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 1103469879568367636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742821) (lf 8191120057635816423436) (lf 7315742821) (lf 7315742821))) (node (node (lf 14026940557) (lf 123154362793995) (lf 14026940557) (lf 14026940557)) (node (lf 11879702695) (lf 9371810775139363586092) (lf 11879702695) (lf 11879702695)) (node (lf 1531274456747098180) (lf 134702523875376) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 1026920779659116598) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 1144042956669141044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 5903633718300100444168) (lf 69825498701915) (lf 69825498701915)) (node (lf 3187075) (lf 7969786163542802956324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3473717) (lf 972891881070067792) (lf 1204363)) (node (lf 15100813471) (lf 1008889885857480728) (lf 15100813471) (lf 15100813471)) (node (lf 14161600707) (lf 8634112177562782056544) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 7453376393276635529224) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206988890464952330) (lf 3359079) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 26940786647049) (lf 128649974415400) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1103478675795738646) (lf 6375989323) (lf 6375989323)) (node (lf 16040943791) (lf 7305604288900155785236) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 1116976278524854283) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 9150593961442522431532) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161600663) (lf 1103489673596534846) (lf 14161600663) (lf 14161600663)) (node (lf 25233924214) (lf 828753601236353050) (lf 25233924214) (lf 25233924214))) (node (node (lf 119307817394313) (lf 1116998269764829248) (lf 119307817394313) (lf 119307817394313)) (node (lf 12819194011) (lf 9150593966940080570422) (lf 12819194011) (lf 12819194011)) (node (lf 140202833862863) (lf 7969687068957837836296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3260681) (lf 7231916401692590342182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3227973) (lf 8191327260602071187536) (lf 4630683653)) (node (lf 6644097059) (lf 1008889885857579032) (lf 6644097059) (lf 6644097059)) (node (lf 12027628456416746422278) (lf 1103464381204840456) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040911015) (lf 6051198665889813790732) (lf 16040911015) (lf 16040911015))) (node (node (lf 647199) (lf 3391859) (lf 647199) (lf 647199)) (node (lf 8633859947400709554314) (lf 1008926169741606952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 1103489671583268896) (lf 1712209) (lf 1712209)) (node (lf 16040730801) (lf 972878684514615316) (lf 16040730801) (lf 16040730801))) (node (node (lf 1237015) (lf 136347495235595) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 1026920777309929524) (lf 12282388643) (lf 12282388643)) (node (lf 5973286937) (lf 1103500669518282826) (lf 5973286937) (lf 5973286937)) (node (lf 2105589) (lf 7305676353091263610912) (lf 2105589) (lf 2105589))) (node (node (lf 1269907) (lf 139646433034251) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 8634058116775067467840) (lf 12953575607) (lf 12953575607)) (node (lf 53332287299617) (lf 6125057697579801018376) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 7969876236634862157862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 1035911484024619032) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1103512759717183496) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 1008900880973856812) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 745555) (lf 1103512761596231716) (lf 745555) (lf 745555)) (node (lf 13651140118577370775602) (lf 7305631311597431685142) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12282224791) (lf 9060286516) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 1035947767908483124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 7969624018563054534664) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153061708850118878) (lf 8781532972581023940640) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 2214846487) (lf 1035951066443415563) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1053962166686400584) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 7305676339897124077576) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326235) (lf 882806693846089776) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 891820490707484740) (lf 548883)) (node (lf 1318945) (lf 1117019160485757030) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 8486529214475047567450) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 7231979435594699227144) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 100617059360931) (lf 94562832187432) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027366541) (lf 134702523645972) (lf 14027366541) (lf 14027366541)) (node (lf 69826438324327) (lf 972878683977744396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 11879587985) (lf 83571943833624) (lf 11879587985) (lf 11879587985)) (node (lf 12819226795) (lf 1053936877918814252) (lf 12819226795) (lf 12819226795)) (node (lf 1531274456746983444) (lf 1103496269726875696) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 7986798647) (lf 7305793441184017317910) (lf 7986798647) (lf 7986798647))) (node (node (lf 101715631349911) (lf 1053942377423388726) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288719513) (lf 981884780365283382) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451359) (lf 828744803935240200) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260675) (lf 1071957877390688292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597587) (lf 3424567) (lf 7969885257028256448574) (lf 1597587)) (node (lf 15100813465) (lf 1143997876691861528) (lf 15100813465) (lf 15100813465)) (node (lf 1613893) (lf 9372063005305799114848) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 8781541966586139164680) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187981) (lf 3391851) (lf 1187981) (lf 1187981)) (node (lf 1400875) (lf 1008906378532012072) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1103496267982045206) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 7969714097152671875092) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161207443) (lf 9060122664) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 9150611975841031946284) (lf 11879702701) (lf 11879702701)) (node (lf 16577519767) (lf 1103512763341062206) (lf 16577519767) (lf 16577519767)) (node (lf 16712130745) (lf 7969885237237047148570) (lf 16712130745) (lf 16712130745))) (node (node (lf 7969714099905612644488) (lf 119856096297032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12752076954) (lf 9371972910223507357750) (lf 12752076954) (lf 12752076954)) (node (lf 14967070879) (lf 6125039683181291503624) (lf 14967070879) (lf 14967070879)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 1116976278525083672) (lf 15235063971) (lf 15235063971)) (node (lf 12027736546106338197510) (lf 1103473177297993736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 828743704692031500) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 1144034160575987752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 1103503965234642976) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17248690353) (lf 7453376399873705295892) (lf 17248690353) (lf 17248690353))) (node (node (lf 10256524826167014998022) (lf 94561490010123) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 29140480991253) (lf 1144014369366392884) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426767385) (lf 1103512764549021776) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826438225983) (lf 7674638256163890004000) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698111123) (lf 1026940571136852058) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372719) (lf 8634085138372831739968) (lf 106115691372719) (lf 106115691372719)) (node (lf 12986944728738332016672) (lf 7969732104954111623176) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227927) (lf 7674737338654227218470) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 125355869642914) (lf 8412697165899917639704) (lf 125355869642914) (lf 125355869642914)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 6493974566855176880140) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1116987273641361452) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 101166210834470) (lf 1794259) (lf 1794259)) (node (lf 2007219) (lf 7674584207470803320854) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 125353386082356) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 1026943867054456884) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 5903624711100845686792) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1148553160883421374) (lf 8191246169420499304480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112411) (lf 1117015861950873696) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1035951066443415624) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 828759097586614280) (lf 1859683) (lf 1859683)) (node (lf 3277089) (lf 999900284157935664) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 1071964475802632260) (lf 1138821)) (node (lf 10625612834976808763408) (lf 1117021358502264843) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 9150621008329054142554) (lf 5033746499) (lf 5033746499)) (node (lf 1603340847750594628) (lf 7969849198544423469064) (lf 1603340847750594628) (lf 1603340847750594628))) (node (node (lf 1155211) (lf 3539297) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 1116987273641295912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13557596300) (lf 1103496267847827476) (lf 13557596300) (lf 13557596300)) (node (lf 13503584176538450182190) (lf 8191327223218675843084) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1204243) (lf 83572212432920) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 14967054535) (lf 134702926594110) (lf 14967054535) (lf 14967054535)) (node (lf 17114783975) (lf 7674737329858134196246) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007063) (lf 105562176553024) (lf 119309428007063) (lf 119309428007063)) (node (lf 105565532897432) (lf 8265123229802647207990) (lf 105565532897432) (lf 105565532897432)) (node (lf 12913288357382577569822) (lf 7969669054559328321544) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3416479) (lf 7674737337554715590692) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 3277119) (lf 7969930296323065118788) (lf 872488965)) (node (lf 123708011454609) (lf 8264916047727113371672) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778560517) (lf 9372063007504822370404) (lf 6778560517) (lf 6778560517)) (node (lf 13208400242012121219142) (lf 8781559980984648679432) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 11610988677) (lf 3162479) (lf 11610988677) (lf 11610988677)) (node (lf 10994736874783047434250) (lf 981890277923356712) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040730831) (lf 1103472078994309146) (lf 16040730831) (lf 16040730831)) (node (lf 140203773485263) (lf 7305658332095684329492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 105562176487464) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 1108004269683425430) (lf 1103503967650562116) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 9445854497302812229816) (lf 7674584212968361459744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7969822190145161560200) (lf 125353386082376) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356211759) (lf 9371999931821271629878) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 7010483398720960593928) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 936849888703545382) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 12013887651) (lf 8633895965198249279512) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 101164197568520) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 7453151215494289850380) (lf 1892581) (lf 1892581))) (node (node (lf 1302667) (lf 3449251) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292772) (lf 1053967664244621352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206735) (lf 1103478676735262756) (lf 15101206735) (lf 15101206735)) (node (lf 974931) (lf 8781541973183208931348) (lf 974931) (lf 974931))) (node (node (lf 87421443301523) (lf 981879285827190828) (lf 87421443301523) (lf 87421443301523)) (node (lf 169328347742228) (lf 119852807815220) (lf 169328347742228) (lf 169328347742228)) (node (lf 136904298930329) (lf 5460866824533992112136) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544365527102) (lf 972878685319921696) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805747853) (lf 1053962168632688730) (lf 10805747853) (lf 10805747853)) (node (lf 12819292335) (lf 9371972915721065496640) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179297) (lf 7231871349203642138632) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408153) (lf 8191291208715307974694) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355869642884) (lf 8412724187497681911832) (lf 125355869642884) (lf 125355869642884)) (node (lf 13893198019) (lf 134702523580428) (lf 13893198019) (lf 13893198019)) (node (lf 131407411962027) (lf 6493992581253686394892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 8412535047308448284716) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1103496269055787046) (lf 14698569875) (lf 14698569875)) (node (lf 1859795) (lf 7674593214670058078230) (lf 1859795) (lf 1859795))) (node (node (lf 48929945346057) (lf 128649974415371) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 1144037459110920244) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 7010429355525432049672) (lf 122060489244826) (lf 122060489244826)) (node (lf 17249067201) (lf 7305658340891777351716) (lf 17249067201) (lf 17249067201))) (node (node (lf 6375858207) (lf 1035953267681312868) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 1053967664244621384) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 7453277314084833198088) (lf 6778806307) (lf 6778806307)) (node (lf 3211559) (lf 7674728336952530599984) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 7969885249331675054128) (lf 155653)) (node (lf 10671579287) (lf 1117018060974129252) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695649) (lf 1144042956669141064) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 882806691161735176) (lf 15369789635) (lf 15369789635))) (node (node (lf 79791760605869320014209030) (lf 3473755) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 30239724199971) (lf 9150611964845915668504) (lf 30239724199971) (lf 30239724199971)) (node (lf 15772377291) (lf 1103503963892465676) (lf 15772377291) (lf 15772377291)) (node (lf 130857655943338) (lf 7305658327697637818380) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 9731940489) (lf 9060024331) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 6241853461) (lf 1103496269324222506) (lf 6241853461) (lf 6241853461)) (node (lf 2007269) (lf 7969786155846221561878) (lf 2007269) (lf 2007269))) (node (node (lf 10330573015638421454868) (lf 100064618414134) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505322647) (lf 1117019159478976564) (lf 135802505322647) (lf 135802505322647)) (node (lf 794717) (lf 7969660047360073564168) (lf 794717) (lf 794717)) (node (lf 2105537) (lf 7231916400593078714404) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1204359) (lf 3375413) (lf 1071965575314260038) (lf 1204359)) (node (lf 10625756967207516176400) (lf 819738698689347608) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 14161584323) (lf 8634103170363527299168) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 7969876220142187741192) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26940786663461) (lf 119852807651368) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 1103469879702585366) (lf 6376005711) (lf 6376005711)) (node (lf 16040943847) (lf 7674521155976508391444) (lf 16040943847) (lf 16040943847))) (node (node (lf 5570224147) (lf 1035911486239457304) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 8412724198492798189612) (lf 35737416605737) (lf 35737416605737)) (node (lf 16577667223) (lf 134704671424600) (lf 16577667223) (lf 16577667223)) (node (lf 2023607) (lf 8191291199919214952470) (lf 2023607) (lf 2023607))) (node (node (lf 119307280490633) (lf 1026926274868150283) (lf 119307280490633) (lf 119307280490633)) (node (lf 136352328261784) (lf 9371927874227233570870) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321423) (lf 7305604282303086018568) (lf 15101321423) (lf 15101321423)) (node (lf 3178761) (lf 8191327236412815376420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 8781587036667273412678) (lf 2483134469)) (node (lf 3422855203) (lf 864774695634239512) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 134699302215688) (lf 1630279) (lf 1630279)) (node (lf 15504007335) (lf 5534689831825006821388) (lf 15504007335) (lf 15504007335))) (node (node (lf 647179) (lf 3342703) (lf 647179) (lf 647179)) (node (lf 11745452195) (lf 128649974579240) (lf 11745452195) (lf 11745452195)) (node (lf 16040714439) (lf 1103473178908606496) (lf 16040714439) (lf 16040714439)) (node (lf 1958065) (lf 7674638249566820237332) (lf 1958065) (lf 1958065))) (node (node (lf 10268876947) (lf 126452897726504) (lf 10268876947) (lf 10268876947)) (node (lf 3691405347) (lf 100060390408244) (lf 3691405347) (lf 3691405347)) (node (lf 8120967257) (lf 1103503967784779846) (lf 8120967257) (lf 8120967257)) (node (lf 1007709) (lf 7305658338692754096160) (lf 1007709) (lf 1007709))) (node (node (lf 10671579283) (lf 136348502523976) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 1116998268757803072) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332689952801) (lf 7969714090555602108424) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 9150449835259330035736) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 1103496267042521096) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7305586270103599759372) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 864785690750517292) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712273) (lf 1103496268921569316) (lf 1712273) (lf 1712273)) (node (lf 811091) (lf 8191327227616722354196) (lf 811091) (lf 811091))) (node (node (lf 12282175639) (lf 1116987274916986924) (lf 12282175639) (lf 12282175639)) (node (lf 34638307581975) (lf 139646433034292) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 7231754255613330292744) (lf 52232909905947) (lf 52232909905947)) (node (lf 140204310388927) (lf 7305793446681575456800) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10738630796) (lf 1026943869403299936) (lf 10738630796) (lf 10738630796)) (node (lf 140200551833775) (lf 1008926169741606984) (lf 140200551833775) (lf 140200551833775)) (node (lf 123709622460577) (lf 8191102041038283653128) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244315) (lf 972878685991010346) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286731) (lf 3195179) (lf 891817192172601406) (lf 286731)) (node (lf 14966579351) (lf 1144039658134208523) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119008) (lf 8634085152666482901082) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007331) (lf 972878683709308936) (lf 15504007331) (lf 15504007331))) (node (node (lf 83572078723204) (lf 3277151) (lf 83572078723204) (lf 83572078723204)) (node (lf 88859811084653856798556166) (lf 9372062965723380514840) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415749) (lf 1103472078591655956) (lf 14027415749) (lf 14027415749)) (node (lf 7315742765) (lf 7231916387398939181068) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715081) (lf 126452897726475) (lf 10805715081) (lf 10805715081)) (node (lf 12819243183) (lf 981879282807144492) (lf 12819243183) (lf 12819243183)) (node (lf 1531274456747098132) (lf 1103489672657010736) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 8121147447) (lf 972878684648833046) (lf 8121147447) (lf 8121147447))) (node (node (lf 101715094462613) (lf 1026920777309929483) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 1144050653250650164) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701903) (lf 6051207670890045292552) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195139) (lf 891813892295540772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3506485) (lf 999913478834339920) (lf 1335435)) (node (lf 123708011454623) (lf 1026904284635398168) (lf 123708011454623) (lf 123708011454623)) (node (lf 15235342531) (lf 9150621011627589025888) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 7674737322161552801800) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1206988890263601156) (lf 3408231) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1333091880732508196) (lf 136347495333928) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 828750302298767380) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 1143997877296545816) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 9371954890327439704108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716423) (lf 1103490773108179006) (lf 16577716423) (lf 16577716423)) (node (lf 206716307161176) (lf 891813891624452122) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119309428072601) (lf 1116998268757737483) (lf 119309428072601) (lf 119309428072601)) (node (lf 12013887643) (lf 9371954895824997842998) (lf 12013887643) (lf 12013887643)) (node (lf 140202833862815) (lf 8191047997842755108872) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293449) (lf 7305703377987562766374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 8781623070961850581072) (lf 9463472261)) (node (lf 11208532131) (lf 1026904284635496472) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1103466580228128776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 6124985642184786214924) (lf 16577781959) (lf 16577781959))) (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (node (lf 1417261) (lf 1026940568519524392) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 1103490771094913056) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105553) (lf 7305766418486741418004) (lf 2105553) (lf 2105553))) (node (node (lf 30238247673875) (lf 139647037456424) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388627) (lf 1035927976698888244) (lf 12282388627) (lf 12282388627)) (node (lf 8120901657) (lf 1103503968053215306) (lf 8120901657) (lf 8120901657)) (node (lf 2097396) (lf 828759099197227040) (lf 2097396) (lf 2097396))) (node (node (lf 14698111123) (lf 1008926172358901850) (lf 14698111123) (lf 14698111123)) (node (lf 12953575599) (lf 9150566950839874437184) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 6493992579054663139336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 8191237165519779430438) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1053925882802536472) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 1103463281961631756) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076604459) (lf 7453178237092054122508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 3441021) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634470540) (lf 1026915279751774252) (lf 96768634470540) (lf 96768634470540)) (node (lf 680003) (lf 1103475378334548006) (lf 680003) (lf 680003)) (node (lf 2023669) (lf 7674566193072293806102) (lf 2023669) (lf 2023669))) (node (node (lf 6715326495144419672198) (lf 123154362794036) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437512780695877238806) (lf 1053962166686400564) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 8781280757807751200776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708850118846) (lf 7453376406470775062560) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 4228128799) (lf 1053965465221332999) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1117012562409111624) (lf 35738356162593) (lf 35738356162593)) (node (lf 1153045214564909216) (lf 7453250292487068925960) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3391789) (lf 936856486981271620) (lf 548899)) (node (lf 53330676293663) (lf 1117019159478976523) (lf 53330676293663) (lf 53330676293663)) (node (lf 4765294659) (lf 8634103167064992415834) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7305766411889671651336) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3440993) (lf 221195) (lf 221195)) (node (lf 127005338427555) (lf 981879282806915112) (lf 127005338427555) (lf 127005338427555)) (node (lf 13960298692) (lf 1103486372243030036) (lf 13960298692) (lf 13960298692)) (node (lf 61030076833839) (lf 7305793435686459179020) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027071633) (lf 83572212269080) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 1116987273641525292) (lf 16040452267) (lf 16040452267)) (node (lf 14967054547) (lf 1103500667773452336) (lf 14967054547) (lf 14967054547)) (node (lf 17114800375) (lf 7674728322658879438870) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307817394327) (lf 1053942377691824182) (lf 119307817394327) (lf 119307817394327)) (node (lf 136902151184567) (lf 1008906378532159542) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756454942) (lf 7231799291609604079624) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3318163) (lf 7305766427282834440228) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3522871) (lf 7969930293024530235454) (lf 1597603)) (node (lf 12953329809) (lf 774702702281457688) (lf 12953329809) (lf 12953329809)) (node (lf 4899512387) (lf 9150621013826612281444) (lf 4899512387) (lf 4899512387)) (node (lf 65428391780423) (lf 7674755336560062316552) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 11611021453) (lf 3441003) (lf 11611021453) (lf 11611021453)) (node (lf 58826892337187) (lf 1026920777309929512) (lf 58826892337187) (lf 58826892337187)) (node (lf 14027448523) (lf 1103500666028621846) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485287) (lf 7305649324896429572116) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 12013756563) (lf 3489988619) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 9371972904725949218860) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621060294) (lf 1103490773510832196) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 17249018073) (lf 6125057710773940551712) (lf 17249018073) (lf 17249018073))) (node (node (lf 7969822190145161576596) (lf 123151745351687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11946770586) (lf 8634112154473037873206) (lf 11946770586) (lf 11946770586)) (node (lf 17114587343) (lf 6272613635771236352008) (lf 17114587343) (lf 17114587343)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1143997876691959832) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 1103475376321282056) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7010429357724455305228) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 1026943867054456872) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791076880) (lf 1103512761327796256) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 140753461969072) (lf 7674737328758622568468) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 10256632912558071889926) (lf 819749699241558060) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 169328347856932) (lf 1008911876090232884) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950553) (lf 1103503968992739416) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529118) (lf 855785095008075808) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805797013) (lf 1035947770123173978) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117047) (lf 9150593972437638709312) (lf 140200686117047) (lf 140200686117047)) (node (lf 12986944727638820388896) (lf 6494001586253917896712) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3277079) (lf 7969885243834116915238) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293829) (lf 3391829) (lf 22541129293829) (lf 22541129293829)) (node (lf 1026915284114751620) (lf 8634058094784834912280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12175256455500754599946) (lf 1103473177566429196) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288167125515646877738) (lf 7305631306099873546252) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1144008871808237612) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 1103489671985922086) (lf 1728707) (lf 1728707)) (node (lf 2023651) (lf 7969732112650693017622) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 126452897726516) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 1035951066443415604) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 6124985639985762959368) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067257) (lf 7674755349754201849888) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596059) (lf 1117015860944044043) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 1053965465221333064) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 7010555456314998652936) (lf 6913040483) (lf 6913040483)) (node (lf 3326241) (lf 7305766433879904206896) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 909835988728627270) (lf 1204357)) (node (lf 10625756950164884619280) (lf 1144042956669141003) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5570617411) (lf 9371981937213971415130) (lf 5570617411) (lf 5570617411)) (node (lf 1603340847750594596) (lf 8191210127429340741640) (lf 1603340847750594596) (lf 1603340847750594596))) (node (node (lf 1269899) (lf 3228003) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 1144008871808172072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13960249484) (lf 936830094608564244) (lf 13960249484) (lf 13960249484)) (node (lf 13503516619794991923246) (lf 6124994653782087483412) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1543675923) (lf 981868290710913048) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 8486484153190006341676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577716441) (lf 134703329247300) (lf 16577716441) (lf 16577716441)) (node (lf 2089207) (lf 7969885235038023893014) (lf 2089207) (lf 2089207))) (node (node (lf 88520954912905) (lf 981890277923356683) (lf 88520954912905) (lf 88520954912905)) (node (lf 136352328261814) (lf 8412697182392592056374) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 8191029983444245594120) (lf 15101321435) (lf 15101321435)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3309887) (lf 8191291225207982391364) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 8412490000317058220056) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11953940559313576148996) (lf 9150639029324633423974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13208400242012121219110) (lf 7969930263337716285448) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1417357) (lf 3244399) (lf 1417357) (lf 1417357)) (node (lf 11745468587) (lf 1026926274868150312) (lf 11745468587) (lf 11745468587)) (node (lf 13893198023) (lf 134702523695130) (lf 13893198023) (lf 13893198023)) (node (lf 140203773485231) (lf 7674593213570546450452) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3556941843) (lf 105557411561483) (lf 3556941843) (lf 3556941843)) (node (lf 12953460881) (lf 9150638997438796218412) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568620961942) (lf 1103512763743715396) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1040507) (lf 7969732118148251156512) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 125353654517832) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 9372062982216054931510) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690051161) (lf 7231844327605877866504) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162383) (lf 972878685722574886) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 15235113123) (lf 9150404799263056248856) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 1103486371437723656) (lf 48933166964805) (lf 48933166964805)) (node (lf 16711999717) (lf 7674512144379207122956) (lf 16711999717) (lf 16711999717))) (node (node (lf 1433739) (lf 3473785) (lf 1433739) (lf 1433739)) (node (lf 11068532857727317475340) (lf 1117018059967332392) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1712335) (lf 134702523777060) (lf 1712335) (lf 1712335)) (node (lf 974899) (lf 7674755343157132083220) (lf 974899) (lf 974899))) (node (node (lf 100615582834835) (lf 981879282806915083) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 123151745351732) (lf 1499191) (lf 1499191)) (node (lf 136354476007576) (lf 5903588682303826657288) (lf 136354476007576) (lf 136354476007576)) (node (lf 141304358953151) (lf 999900283084193824) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87971266199692) (lf 1053962166686400523) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819292319) (lf 9371981922920320254016) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 7305658325498614562824) (lf 141302345490641) (lf 141302345490641)) (node (lf 3424537) (lf 8191327237512327004198) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (node (lf 1368103) (lf 8486511163792654336024) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 1103489670241091596) (lf 14698537163) (lf 14698537163)) (node (lf 131407411765419) (lf 828752500785184780) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 8633895976193365557292) (lf 3154468903) (lf 3154468903)) (node (lf 5973368853) (lf 1103500667102363686) (lf 5973368853) (lf 5973368853)) (node (lf 1859763) (lf 7969741119849947774998) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 128652189450292) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802102669479) (lf 1053967664244621364) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 7231790284410349322248) (lf 122060489179290) (lf 122060489179290)) (node (lf 2105593) (lf 7674593222366639472676) (lf 2105593) (lf 2105593))) (node (node (lf 10805829787) (lf 1035953265466703883) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1117018059967332424) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 7674638242969750470664) (lf 7181492323) (lf 7181492323)) (node (lf 3227943) (lf 7969876242132420296752) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3457321) (lf 8191246178216592326704) (lf 286725)) (node (lf 12819095707) (lf 1117018059967332363) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 1144050653250650184) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 891813890416492552) (lf 15369789603) (lf 15369789603))) (node (node (lf 684626317392527492) (lf 3490139) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 56628540137507) (lf 9371972893730832941080) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314800843) (lf 1103512759985618956) (lf 129207314800843) (lf 129207314800843)) (node (lf 129207784521898) (lf 7453232280287582666764) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715085) (lf 100064618266635) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 5973254165) (lf 1103500667370799146) (lf 5973254165) (lf 5973254165)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421438472) (lf 981884783385329718) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7010591510958326464662) (lf 1144040757645852724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 7305703376888051138596) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335431) (lf 3391797) (lf 936859785516154954) (lf 1335431)) (node (lf 10805829785) (lf 864774695634141208) (lf 10805829785) (lf 10805829785)) (node (lf 15235326147) (lf 9150612004428334268512) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 8191237149027105013768) (lf 15369789605) (lf 15369789605))) (node (node (lf 1206973497100812292) (lf 3506533) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 22542605918217) (lf 123151745187880) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 1103472078725873686) (lf 7449747535) (lf 7449747535)) (node (lf 17114718443) (lf 7969669061156398088212) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 1053925884748972056) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8486511174787770613804) (lf 35737416605713) (lf 35737416605713)) (node (lf 14967005383) (lf 134705074077790) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 8781623039076013375510) (lf 2039929) (lf 2039929))) (node (node (lf 119309428007061) (lf 1035933474257109003) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819259563) (lf 8412724203990356328502) (lf 12819259563) (lf 12819259563)) (node (lf 17114603743) (lf 7453178234893030866952) (lf 17114603743) (lf 17114603743)) (node (lf 3211529) (lf 828755801064947750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8191327255104513048646) (lf 4630618117)) (node (lf 2886000675) (lf 83567715975192) (lf 2886000675) (lf 2886000675)) (node (lf 56629748359235) (lf 1103458883646619656) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577847527) (lf 5682263784414951669772) (lf 16577847527) (lf 16577847527))) (node (node (lf 385031) (lf 3482023) (lf 385031) (lf 385031)) (node (lf 15772016811) (lf 136347495497768) (lf 15772016811) (lf 15772016811)) (node (lf 16040845519) (lf 1103478676466827296) (lf 16040845519) (lf 16040845519)) (node (lf 17248936145) (lf 891813891221798932) (lf 17248936145) (lf 17248936145))) (node (node (lf 10268876933) (lf 128652189450280) (lf 10268876933) (lf 10268876933)) (node (lf 3691405331) (lf 981884780365135924) (lf 3691405331) (lf 3691405331)) (node (lf 6510288921) (lf 1103512763877933126) (lf 6510288921) (lf 6510288921)) (node (lf 893021) (lf 7674593220167616217120) (lf 893021) (lf 893021))) (node (node (lf 1302683) (lf 136348770959432) (lf 1302683) (lf 1302683)) (node (lf 96114251527134608588390430) (lf 8265123235300205346880) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332555800609) (lf 8191075019440519381000) (lf 53332555800609) (lf 53332555800609)) (node (lf 3326223) (lf 7453367402570055188518) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 1008889885857742872) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933703852101) (lf 1103500665089097736) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084363) (lf 7674521151578461880332) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 94562832252972) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206673) (lf 1103500666968145956) (lf 15101206673) (lf 15101206673)) (node (lf 811059) (lf 7305604289999667413014) (lf 811059) (lf 811059))) (node (node (lf 100615985488019) (lf 100064618266676) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 1008926169741606964) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 7674728328156437577760) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302559) (lf 1026943869671735392) (lf 1302559) (lf 1302559)) (node (lf 140200551833759) (lf 1026940568519524424) (lf 140200551833759) (lf 140200551833759)) (node (lf 141302345441441) (lf 8781397851398063046664) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277083) (lf 7674737340853250474026) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548875) (lf 3309867) (lf 936853188446388286) (lf 548875)) (node (lf 14966841503) (lf 1053968765702455398) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231053472) (lf 9150593986731289870426) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772442819) (lf 999900281473581064) (lf 15772442819) (lf 15772442819))) (node (node (lf 83572548509830) (lf 3318163) (lf 83572548509830) (lf 83572548509830)) (node (lf 88859811120685952419553286) (lf 819749693805658152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027415693) (lf 1103473178103300116) (lf 14027415693) (lf 14027415693)) (node (lf 7315693613) (lf 891813890684928012) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456905) (lf 83571943735320) (lf 11879456905) (lf 11879456905)) (node (lf 16040468655) (lf 1008900880974020652) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257321074708) (lf 1103490772168654896) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 8523800679) (lf 7305766419586253045782) (lf 8523800679) (lf 8523800679))) (node (node (lf 119307280507029) (lf 1035927978913873974) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651826838) (lf 8412580088802280210486) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701855) (lf 6124994647185017716744) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227907) (lf 936849888569327652) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1071975470918910040) (lf 1597579)) (node (lf 10805780625) (lf 1053925882802274328) (lf 10805780625) (lf 10805780625)) (node (lf 14161633475) (lf 9150639026026098540640) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7969885227341442498568) (lf 1892455) (lf 1892455))) (node (node (lf 9731940485) (lf 3457383) (lf 9731940485) (lf 9731940485)) (node (lf 1333088032240467976) (lf 139646432870440) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989319) (lf 1103489670912180246) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7231844334202947633172) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403111059) (lf 1143997876691730443) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681310224) (lf 8486529189186280128556) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14966907031) (lf 1103496270666399806) (lf 14966907031) (lf 14966907031)) (node (lf 25233924184) (lf 936849887898239002) (lf 25233924184) (lf 25233924184))) (node (node (lf 119309428007049) (lf 1144019866924613643) (lf 119309428007049) (lf 119309428007049)) (node (lf 12752142506) (lf 8634103147273783115830) (lf 12752142506) (lf 12752142506)) (node (lf 14967070927) (lf 8781343808202534502408) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 7674638259462424887334) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 1035911484024455192) (lf 11476967587) (lf 11476967587)) (node (lf 12027736542807803314182) (lf 1103469878763061256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 6272559594774731063308) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590002182) (lf 3473779) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 1053962166686400552) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750363153) (lf 1103496268653133856) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105521) (lf 7305793440084505690132) (lf 2105521) (lf 2105521))) (node (node (lf 30238650343447) (lf 139646432772107) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466531) (lf 1053942375476805684) (lf 1466531) (lf 1466531)) (node (lf 66526963769417) (lf 1103500669920936016) (lf 66526963769417) (lf 66526963769417)) (node (lf 2089087) (lf 7231916398394055458848) (lf 2089087) (lf 2089087))) (node (node (lf 1794203) (lf 1026940568519524359) (lf 1794203) (lf 1794203)) (node (lf 12953575583) (lf 9371927879724791709760) (lf 12953575583) (lf 12953575583)) (node (lf 12986944728738600517664) (lf 828752500516749320) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162391) (lf 8781532975879558823974) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 1116976278525247512) (lf 125905692565667) (lf 125905692565667)) (node (lf 12101460473106039095364) (lf 1103464381473275916) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 109412288176133265261609034) (lf 6051252709085342334988) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 1035922479140732972) (lf 95119165653132) (lf 95119165653132)) (node (lf 679955) (lf 1103478676869480486) (lf 679955) (lf 679955)) (node (lf 2007267) (lf 7969714098252183502870) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 123154631229492) (lf 1253401) (lf 1253401)) (node (lf 105015777091763) (lf 1117012562409111604) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825608357357895706) (lf 5534689829625983565832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708849987774) (lf 7674737335355692335136) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6375612447) (lf 1053965467167572064) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 1144034160575987784) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 7674611221371986198536) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211553) (lf 936849889374634032) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440941) (lf 972885284000301124) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1144040757645852683) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 9150612001129799385178) (lf 5033730115) (lf 5033730115)) (node (lf 59930162520101) (lf 7453340364479616499720) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 352267) (lf 3490145) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 1008900880973791272) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362766885004) (lf 1103489670777962516) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826438324303) (lf 7674737324360576057356) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14027202705) (lf 819738704125280280) (lf 14027202705) (lf 14027202705)) (node (lf 12819226791) (lf 1144008871808401452) (lf 12819226791) (lf 12819226791)) (node (lf 14564352199) (lf 1103503966308384816) (lf 14564352199) (lf 14564352199)) (node (lf 2040055) (lf 7969876227838769135638) (lf 2040055) (lf 2040055))) (node (node (lf 101715094462601) (lf 1116992771199516683) (lf 101715094462601) (lf 101715094462601)) (node (lf 136901614297241) (lf 1026920777310076982) (lf 136901614297241) (lf 136901614297241)) (node (lf 12913288357932669026334) (lf 7305586267904576503816) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3326211) (lf 7305793448880598712356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7674737355146901635140) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 774702703623634968) (lf 15100813457) (lf 15100813457)) (node (lf 6778560579) (lf 9150639028225121796196) (lf 6778560579) (lf 6778560579)) (node (lf 61029808136231) (lf 7969903241739952013320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11610988677) (lf 3457387) (lf 11610988677) (lf 11610988677)) (node (lf 10994466657705893576714) (lf 1053942375476805672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448519) (lf 1103503964563554326) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 7674584206371291693076) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 100064618266664) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 8634112148975479734316) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917878626533526) (lf 1103496271069052996) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 17249018041) (lf 6493992592248802672672) (lf 17249018041) (lf 17249018041))) (node (node (lf 7969822186296669536392) (lf 123154362794056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465551409306) (lf 9371981917422762115126) (lf 104465551409306) (lf 104465551409306)) (node (lf 17114587295) (lf 6493974564656153624584) (lf 17114587295) (lf 17114587295)) (node (lf 3260685) (lf 891813892429758502) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 819738699897421848) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 1103478674856214536) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 7231790286609372577804) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (node (lf 59926672416805) (lf 1053965465221333032) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396644407632502259728) (lf 1103473179177041956) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 7969885233938512265236) (lf 1007735) (lf 1007735))) (node (node (lf 10256632915856673923078) (lf 864785690750451723) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 169328347856916) (lf 1026926274868150324) (lf 169328347856916) (lf 169328347856916)) (node (lf 15101272217) (lf 1103512765085892696) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544902529086) (lf 891813892027105312) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797005) (lf 1035947767908483083) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117039) (lf 8634103152771341254720) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025179345) (lf 828753600028393480) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293463) (lf 8191246172719034187814) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133852209157) (lf 3424597) (lf 40133852209157) (lf 40133852209157)) (node (lf 125355399856260) (lf 9150566928849641881624) (lf 125355399856260) (lf 125355399856260)) (node (lf 12175328513094792527882) (lf 1103475376589717516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176132714901618730) (lf 7453205258689818394636) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1103490771497566246) (lf 1728659) (lf 1728659)) (node (lf 2023635) (lf 828753600967917590) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 128649974415367) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015777091735) (lf 1053965465221333044) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 6493920521460625080328) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 828753601907441700) (lf 2105599) (lf 2105599))) (node (node (lf 4228112407) (lf 1117015862219309152) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1117015860944044104) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 7231916385199915925512) (lf 7181475939) (lf 7181475939)) (node (lf 3195173) (lf 7305793455477668479024) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 936857586492899398) (lf 1335429)) (node (lf 10625756967207516225560) (lf 1144050653250650123) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 6644359235) (lf 9150639022727563657306) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 7305793433487435923464) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1400971) (lf 3375461) (lf 1400971) (lf 1400971)) (node (lf 1035927981061849222) (lf 100059182432296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1103500665894404116) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 828744804740546580) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1812111379) (lf 1008889888475185176) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 14967054487) (lf 134703463465030) (lf 14967054487) (lf 14967054487)) (node (lf 17114783927) (lf 8191246163922941165590) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349909) (lf 1008911878707740736) (lf 101715631349909) (lf 101715631349909)) (node (lf 1116998273120780440) (lf 8486484158687564480566) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123710025195727) (lf 8781325793804024987656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 1335331) (lf 8633850929201975492632) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9371999958209550696550) (lf 15369543875) (lf 15369543875)) (node (lf 13208400238163494748198) (lf 8191327221019652587528) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 253969) (lf 3260783) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 119852807815208) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 1103489671180615706) (lf 14966972619) (lf 14966972619)) (node (lf 9372022478413690945710) (lf 8781397857995132813332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3556974613) (lf 9060286504) (lf 3556974613) (lf 3556974613)) (node (lf 864788446912544912) (lf 9371999926323713490988) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568218308758) (lf 1103492972668338246) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007723) (lf 6494001599448057430048) (lf 1007723) (lf 1007723))) (node (node (lf 1270031589404983306) (lf 126452897726536) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 69823350956079) (lf 981890277923422272) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690051105) (lf 7305631303900850290696) (lf 53332690051105) (lf 53332690051105)) (node (lf 3211535) (lf 999900283486847014) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 8338730055520019054755) (lf 864774696171208728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1103489669972656136) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040039) (lf 7969660049559096819724) (lf 2040039) (lf 2040039))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786243596) (lf 1144039658134208552) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15101206735) (lf 1103486373316771876) (lf 15101206735) (lf 15101206735)) (node (lf 1007715) (lf 7969930269934786052116) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 1035922481355735084) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 125351037042740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 6124949611188743929864) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 1071957877122252832) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10738679956) (lf 1117012563415990362) (lf 10738679956) (lf 10738679956)) (node (lf 17114325175) (lf 9150639008433912496192) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 7453232278088559411208) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522841) (lf 8781623047872106397734) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79790579942186610048679940) (lf 3359067) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56627600613411) (lf 8634085116382599184408) (lf 56627600613411) (lf 56627600613411)) (node (lf 15772278987) (lf 1103490769752735756) (lf 15772278987) (lf 15772278987)) (node (lf 129207851638955) (lf 7305649320498383061004) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 9150404810258172526636) (lf 4228243499) (lf 4228243499)) (node (lf 6241804357) (lf 1103503965637296166) (lf 6241804357) (lf 6241804357)) (node (lf 1728691) (lf 7674611229068567592982) (lf 1728691) (lf 1728691))) (node (node (lf 48930482233365) (lf 136347495333899) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015642841239) (lf 1117018059967332404) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 7305577260705321746440) (lf 120410617757850) (lf 120410617757850)) (node (lf 17249018081) (lf 7969741127546529169444) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805829783) (lf 1053967664244621319) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 1144039658134208584) (lf 141300197744801) (lf 141300197744801)) (node (lf 106993846205060452603936802) (lf 7969786148149640167432) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3260711) (lf 8191237171017337569328) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p42148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ee63dc8800a3b7018c153803f00fd47668b78820a3af05dc07c82a905ee444a8eac3ed065d474e2e284d6a3a31d4c350514f817a0bba889c063229e223c400828b0022001c889514f80c61eb43eb914ea283450414751cf80c605dc0ab483b918220ea88fc0cf223e088a8e6c7d30fc9449600b80cf224a1e32407c88f101d212e469884aa39709cc13b91c9849e0bb28e3c12722fd216641f8858a27744ec06751c580ae0b948e1c24f04e11efe3df80cea24f033c89381bea0f7033c26b907b0f7947068d083f4a37f042419f51bda2e2086a8ddc33905d944c61269130a35b05dc8d651b9833e0e928dbc06301e2029404091b5a2de1ed28d9c12102a1440e0379102856f025c15b51b1a31a201e40388dca35f0c941fa51ad80c603e40f5821b02a246ae3e987f0a353016c126833904e1469e438883f0f75469640787b9911e1ee28d1c10905ce0cfa8d0c8d910891e563ca8870a33f015c0f1519d86160a6a8cdc72b23331d2446b88eb11d1445e10d91170fe1201e46388070559465e4638806a32b01340f25193846210328c8c4eb0a9a160c87c479f8f3e21ea881c30b2205463e85b85cea31b1c24395518b91f22206475888091b3236c46c51898f8a033a396c7090e5a13ac2c188d70a1a21d64758874a30f155c2f6518589c21b523cdc79b0e9123d647b88f521dd460e0868191010d460625d80eca2ff01b4105837702d9203606791251019202e471880aa2fb1c348b3517b80a242a28bcc06b0222023a8bbc3eb065d45d607d913ca2e7091c31b82908ffb234c3fe51718fe245be46987a8a213019c1549108811b01ac027808ca2db01940a9516b82ee086a89ec065227945a608a85e50479459e1aa9165a1da1caa8a3c80d228e0caa044c04f0111442601e807e8f6723943d95067a2120caa3d1c6eb0e92419c46447598f461d628b1c7a321dd454604b8067048e454415c87fb22c323944065141a2821ff28afc239082145760339150a2b707a406780a722771ef447187b08ff303d416a832a8f3321643cac0cf0f321f1a3c5c7f910021e2c3ca87a510ae44ea8acc7c1019d1e4606787bd0f821e2c3c887a510a644ee89d8082a2af1054067844d0f8245564698852a2a720044478856a2a3091c146514f80fe00140a8514d80a241f28a5c0a5065245263d9914791ca207a8a2c0a1096a03b28a1d143019d44fe89f80ce8fa7234c3e951438fa6450646987c0a27f1f0c84f8150a27b033c3e087910fa60562411c795104544ee004844ca273238c3e7511b80ca446a89bc16f010d44d6032803f01f205dc899c07f220f033c88387a4a2630c5c037837505351f9e46087e6a21f443c3fc512f83e20542896c8e30ff144ae03580868fc723943f1484f91c6213a894c0cf0f821e44429844a8383070406791278fc6449647287bea2471e2c890c7ed0439447e88387eca23b035419f511b8242446606787c1222f1e443e98152a22b049c0b647d58faa23043ff511382a201fc888c7cf221f238c3d247cb91ca1f2a849c0a1212544363ca8800916723ac459427b9002033c3ca87c484e709cc00f827aa217091c1455109819e2074883c8e30f79441603783172207093414d51018e1243ac3ab50ff804200d4138507380a641ca87ec70f0eae1e8e47a87a311cf239c3a4505b8e12416a41ac7770d5a1db23d0c7a1106943ee12b82590e0143e628690f790f61cb43cfc79f11bd43ae47a87a321d543d60b2838ca1e702cc24e50f18e161ca2877c70921b143b646b882791d6209a3cec8d90f3a21141f750eb91aa1ca286dc31f07dd17463a485d121b623a2874c7190e061e041ca873aa1cf094c01b50e5849e015c13a50e38e221d62870c21707e1437e420883191ee20c286ec87521b723ac44950d98e7a1d6284ac8f511ee2092414c749212a20a286bc28306d1233646686eaa1ab139436a487791b621da869c7150ed943462d590c4a19f21cc43fc8f710fd4336089833ea19708e42f850c987620ecc1a782caa18f236c41450c5867a0cd407650c3816608dc0f050c1846a02cc0f050bf8dde1d3285ec311059542ee2428494a173173485bc8d911b6225285ac711077a0da2859c251049e0ed2858c3b1076a027c1278313059542be1e883b0a15b14bc2938138a15701ac0878086a15301ac04650a7814212f4214848aa14b0cac3fc88e3103920de4718836a14701c43908458811301ac086819d0111428642a909f91821f5284ec4590c861934380509b81be039401b50998c46425e3a488a3212b236c476425384a2094c38045378e4214dc03884bd08b1424e25f848aa1231ce4847c1ad0ab9423626380eca1171bd437d8538a113128426a50878b161742842c10d00d606a40435083821a01ac0d58088a10306842ae488b91c6222a83fc06b021e022a83ec06b011541ee47188668a7b14f437b8536a0f317743a65077896e41d6038842108b141ce0358111011541c625c85b8a0df01ac0888088a0db1d241f788e911d6210a3cdc8ed0f3a20a4474879b11ae414a835c5290a2a06d2834c74910fe419e47b88e6a0cb1cac30e906391ae228647588a0a0c31bc43a6505f8cae414282ec5810ad904de096813703bd416e395875711aa416647b88f4a0af153c39750558e1a1cb2829c72d0dba0d52828c25506220a8a827c2830559) (ReplayFast.packedGroup 6 0x1f263e487ed0286086c1aa882710860fba947c5cb04394a363308272a4ab49543d2528b86ba0e72941c8990f8e1e9442c9282a5130c9410d52878f561fcc10e528588da0212941c0832503002422551aba35645b293fc1010b96448644c9120a4fb068c895527ba2da47368e681c2a4f3223c34f46cd8d9a1d3293bc3ff0e9949d68b78082a4e7179c3a65271898a41d28fec0fb08da47f2937c797104949b6028912aa4d71054226526987f20e6a933c71d0ed549961059263824e05b2930c1f1024245b292fc043014949763b4831b07d1451e17a9146a4b707c48b6525987f6480a92bc12103d21ec43f081bea4ab44e40a952318842110a916c7b5243b1f4c8b65147a28e0ae2213c749108e0fc2212c427084a1c0290bc1f51131484e03f9111225d480e39b839ca3fb129c26951fb86361d7c1f451f98ef21c742d3876aa3bf01fc3d2913922d9475e027912aa29703d402282d5229547563fd91d38f6602928e8c7ff213e05628dbc72507210e3e3928388870f0e1c37c838ea2e7454c2265163896647428a5c093229502a604980a884f7019c13d514180ce45023acc73d0eb1456e079915aa13b01c484e51518206485a89ac4a924251e2e034878aa20307ac89a45378a6e14e2871c0fd2405417625291d2a0b70be48ea48f7860647f2479c06922e523c639e916291df024c8db48ed8e7a416a475c1eb2461022e038808a91cb01c490e415383d6054a471c1eb23ad236e25191f891a7024c8fd48d185fa4542466c73d2201231e39e90e28107018c041407f80c601fa040c0630101021603180848cef1cfc33b46738e7e19ca33ac73f0ce919c639f86708cdf1cfc33745738e8215ca2b7c7410add15ae3a0856a837f02540df428b80ce0a2a056c09301590ae604b82b8838702540e1444f80d2113a226c0690899029604980a488ef026423b444b80d2112a229c06908a5114603484508523019c148428d80ce0a32147c067051d0566032815882ab01940aa415780ca055a0a8c06502a111d604c8474814f024c05340ab812602aa15dc097057511e604c84788eab1cf43aa45718e8215c22b6c7410ad923163a0905c8eaf1cf43ab475b8e7a1d6a043c06d010d230e0c9922c9183236c466483391b620ca3eec8db0fb9228e46d88a2917723ac468481591d620522ffc8d30bfd1e3e469878e9133238c8ef478991c61e2242ec8e311752126471885c908f2124423482f909220ba40dc8491035202642488088fbf21243ef48979132225a443c899110d21ee44c887a916f231c45b48af918e22ba42dc8c710b5229646388a48f2f23dc3cb48b191ee22c2455c8f7115520fe41f88c4912320fc4484871907e21c2426c83f1099223e44788c2911b230444647f391821fca3c6c8e50f191fde47287f68e9323cc3a448e991e21d22468c8e90e91233e4778748919323b43a446eb91a21baa44ec8cf0dd51e5e46486ea8bff22742ff40178f2e005a3c9c793002d1e3e3c780168f1b1e3400b47898f12005a8dec0f900c646f2885c067221544be0908065225d494e0f49220a4a30414026912aa33b01bc8ce50bd813e42f282fc06f20bd0a6e037829a854701bc151429f80de0a7a14ec06f05390a8603782a08597027c165445980e211620b6c06d02d9023e035808e8c5b1c14316473b8e061cea8e3c18d238d41fe028907ea49f04448a6508380a6420a828c06f20a149363bc874ca30701b40269182a49701b40ff819302d946f68de807ea4930b34138511583fe01b40c49114a443025491052478c1e00da3d4c7a911a620841975245905620664638818a21303ec88452438f0617a2920c6c10e9948fe03681ff032205b291ec2f901fe0fb4194521581fe485289bc04d020a01ac89b51b383e6019c1b291b2a477219c26a52398b7248de279857ea46b1ddc3b8483d911e20f2889c1f72225219641f8864a15701448554087809e021a3f0c8e30fc148ce04980f505aa0114052511780ca445a918c11d02e20542917c26920c948b603781ff06f605b2915c319245301bc325829ca44f07fc0765225849a09da406c80d0575488e029906e8ad30c5435f45638ad2158c3d147c389721b52067c7c3019d42160289084a443047c0df521f804e007c045521d822e12dc076521b822e486625c80ec815344ec05440878316021a3e6c8c10f99485e23184d2a42b0fb410d51f3909e1e923dec0cf23e61ef2909c06301321e648fb52118fc621428a0d141019d442e17e910aa41f060c10e520d822e4822905c85110bf239442f5209813e0c2407651e180c6033c3de88e30f4a020c003827aa2470cec07648538c6e47823e7d1230f9d1f0606787bd0f82238c46987a510a60204004844a89170284245520790ce135a902c06f061603b2901c46909a145c68b88222a3fb07cc04a91fca40316ec84451ff86ca444a8fec12106ca44f28f7d1ef091547ee01d80a88f8b033c3e2888f11861a828fbc4a100c6106c8fb51f980c647de231844ca3eb02c417851e9a3d2033a8f9c8e310ce134a8f8c06308c611428f7c02901d947b605980eca3d7139407651e98f8245bc04147c78f8e033a8f3c18f0ab9054e031817702a547962e2907aa3c745bc435479180c61e428f0c79908a1477e3de80cea3bb0b34195427b84f60a32465c739073d200647588cb0dd5)) (q (ReplayFast.packedGroup 6 0xc4c07653ab82424eaa9dac683214d4ece08e81211c8d49661ae86f324b21d329d8c351006d4ebe3c687a6a3a7474c3d3511980ca44629d6c05f0c5609da9d5c1f1243a1f940df53a980be00da9d3c337274b02d417653a385ea090c16782b8a74303ac06c9387a43e0a72754c4bd270d3a9e7538ea90a363a8a8a1c1eb2286055a9a7c585269e17329cfc67107724e7615983aea7371b643aa539987524aba9cbd0c710894e561e5939386920eba9c8c0bd03c94e369c68410a71f21cc82c8754a71b4a7c2f8538b8bea1872455c8ab113d4e262ad85eca6f30c4c1f44a1587321cea339c673142a1df49bc5387885211629c2c8a311694e0e05e82f0a6fb0d643738620a6f319cc4f58a14a6ab1c0c991c77d0e99285e1a1882f06a9284643d88e893fb1dfc4f5c7030e9925862c585810b9d19ce33988d726f123c634593228ce719cc50889fd0d1e258444088f12706275e04a8099262d19ce3398a170e7a22ec4f5858313ad27ae9aa89eb0f0628444fe874d0de24df29aac5850ce6285c39e88baa69321d4450861b0dca142a508ca1126d627aa85dc0bd269128469aa843301324de446b8881012a4c5c4eb85850ce6285c39e88bb270a25843468a110c0642ec24286c30d014e1604c937911ae220404a88f1262e4e0e9c089d6a6ab02649bc88d711020254478931713ae16142a288d520b222cc43a8673142e025c28584e90dca4d5450886750d1a25849c0c0bd26ff073c0f153558e12180c242857926aa1a029bbc1650e4a14fa9b9c72507154d5634885870ea927061a183bd06d5243646788b70ce923c69b989d726ee23c427486fb09f613e44e089fd121a235c9aa490d8276243404888750a1e10cc0e7862d00b642cc01b49c191e213a49bb813b26f2235c43a850f087227029bec8b3264628449bdc1cf132312142bf48f191e216144f5937313ae19cc50b937911aa41640e789910af6161c8775379a6aa4dde2a489c0a6eb121497753738b0623c647889d70ce6285c384809501324c5c9b8c88326df2364395535789c217c24d3c72502ca0e2a478c4f3134e4d5c47889eaa6db0b0c1da48f18ce6285c4c881cf11e2161c2bd49a789e64d5c4f5859d0af2269c4fe936b8e0a4da63c1874c934f1a2c4d353678c061a024d3c485142126461dc8673142e073c1d886f306921d344c88787077a269a9b2c23908194d7e1dc83b0a6af151409d934f02764d5c2a2935f26ba275c2e693638b0e4cfa9b0c4850af14d7e9ae84f313ad4d662c5856ea6af19cc50b87090a8a4d5c98fd31f11294d5e09d854526ba275c9ac9356a6bb025404c931709d64d6e44188770a194d662e282130a8a19cc50b8709039e078402a8729027619cc50b8709121a024446b88d510ea416428690d909d20ee42bf83b102560d3c2408036a6af15143398a170b9e161c2c5934713ad4d563398a1726a71c2439453518f0a1d329a7c893112a21d446c850d0db61ca2339c7770ce54d3626585cca6971514286850b027610cc9a4c1e5093a084c26585d4a68f073c995c4f30af519ce99589eb0b4e19ca891c333224519ce93386a70ce628429a0c6ed0e9919ce9a08885116e19cc34589fd268b1c143a65341a65627ac48680910b4e4d0437b876b0d661ac42709343a66617ba9a0c09501324c5c9a089d6a62f160c98b5341a65627ac2d3933f839e15ea99ec6b30d6203b499dd33309ce17ba99cc6b301d94cde3949335a3420fc2999c237045603b2998c3b907e14cae995874d0dde1c144fe868b0d1e28444b086a7265f0b0c341532b8b0a4cac4eb874d0de2073c2d8857aa65b1d2436b8728a6571d0404a809920d24c5a994c2c3075d4c9e353876ca64b093c16553238132025c98d5321a3321ca298fc8d90e514c7625c84e701d919ce04c80970d221a9c339531b8bee19d2339c67314214c663c3874ca62f13ac2b8531580ce215c8aa910d22b200341465313813212b444c53118136041c076489d8c7a22bc44e530f8916108c24e530d80b609da985c7b310a147ce22691f301054866101811524314c26021806501e602944759307a2721ec2982c70504ed4c0e3048680a60303d402380a8a5ff010422f844d25fb47cc0404ffd88be11947fe523f825e48fa97dc5af25f313cc2bc52f7821e4bd6029907ca5e70fb40f691bca5e307dc1b28150a5df13cc2ce8578a5db05b428f81baa5d703dc02380a4a5d307fc1fe823ca5cf00ec05352478c22491a972c5a70bd110ae216842b0e014b8e04b82ff101a1f1c00a92e190b2112a893c09705fe449a406c09705fe203296fd10f05194b761b291b30faa0a2a96dc4070e994b6625b8458a5af1ac43b552d5861a044c1fe833ea5a713ac2b552d1a16609da967c24123b6443c14552cd8f0a1032965c4a511314b263828272a58f1c743bc85a70edd4b1604092c3a36a029a960c46d01024afe3d7887109ad4af6106816ca5771b3c3a652b98d921d3295bd0df07dd4ad635d876aa567043c93e52b18d4e1a1293ec04f24f94abe95283e8a44f01b491352ad8ef61db2955c1ad0bca4aa639c855ca54f07cc0df52a586920ed2951c3cf01d94a86369874ca53f0c34107921aa53b083c846529b8b96134294cc41508954a5e35480ec8fdf087405387b30fdd4a562128442a11b0c6c84652938faa0a3a948c21303b9) (q (ReplayFast.packedGroup 6 0x5446038806b1c8218dc71755058032009c13b807101f640d47ce947123b641368ec832aa06b24fc014801908be18dc22190409d3b0384038806d1e46410c1b28637206a4974826493ba9ba24eca828e9ca9ef0394070807100da53dc2dc4e9d921e01ac74e950f9c7a01bc0358de30032009c36886611bfe09dc1528dd29d3b243c00c80271d3a0a9c154950929723e82a84c019004e1b4433082771f153a76330950892771984a7e94d107360384069823d0e2e53740358019004e09dc74e95031e7a24ec71e8dc529d20a94a86c6d11bfd24ee037806d054e250449d893329d2174c7778893113605cc413884706ae0fc41a083b907213cf6036806b1dea374c0bb8f3c9d3b0064012950b02923a72a85c06f00da01ac6f18efd02ee3d22a84c913121e01bc00c802704ee248c1348f7e9d3b01bc036806b2a12363c0c08e9caa1301bc035817b02ea35d2a83d5032a0b247c2a18918aa07152c2a389b6aa03262414189e89b3f01c4036806b1b2e36346cf8d910c6e0a944a254fda9ba53f248bc65f122d53fe09f8932a9fb1e04038806d0e2e53ee830853aa9b753749ea500b8da2402a48bc90f29b6245aa7cc0e501c201c4036941b0eea16e438b94f789e614eaa77c0e101a601b40b794ef29f205ec0c194f71dd153e6a77816f01c2034c0368f0d02ee53dc7ad54ef82de038406994ef29ef08f43c0941aa9df53bc036806b29eb38340bc8d92a9e33ab4a788d7900da01aca79c1711b2553c60368ead29df01ac6dc4ead9d5a05dc0be8e9e9d5b3ab40b98ee8a3a3474414854ed804a00640a454eb82e63c2a70ec06d00d636741b28e1ca9d3250410b893aa9cf0ef446383ef1203211c48054e5839e077aa71c9b71232085c4cd54e1823a4462a6fc17702fa3a92a6ec73929a1536e1418924a9b30f4420754d780de01b41ef94d586920e42a69c07100da01ac7848e0702ee3d5aa68c07100de01ac0148019004e19842218277299e407c7dd8e0b202a3e3c22f82a7127d533e38186cca99b01bc0358dd71f520aac7bb54cb85520a9c7c154c9930a0a0c4df54c784f6531600a8452a9870aa448754c180da01ac7858e0b02ee3d62a5fc07100d6381c1538f8ca97b01c40358e0705523fb2a5dc019004e09daa5cc66104ed52de037806d07aa0e1aa5ad161296719b415d54b18f56215423194af8896002404054ada222055aa55c2f7262952a617b827a8f171e2c14654a78df61bfc12f54a586920ec2a51c41508ba112aa50c241293f0c14146549d89a249d693a886aa937014c8545499a1361162a4bc4c508b152563289404a5af1ddc96b549381b2035ca48c7690d7d523e38f876ca91b0bec07a9158a91743ec14d486388ee1a744478862a913159c0e14da9812e02546f783ab1b51521e03281f92311521627a84310e01520e17e8290a90307dc0ac52fb88fa4beaa3fc1f1024205c493d547d820a41f2a3dc80328f320fc34e5477a66a1cbaa3ac8cf116e19baa39d30f093151c6a38894304ca25caa38c26b04ce24caa37c06f053a00b4076471b8d5a1c6c3b5537d8e4a1c02310c43926fa143c37286e90c4250fc1ab537d90f221f4452882f26f951b621c946b8bee186aa16c6db0dba50b2a34c201276d519e37285010c41519623f8498a8c716042c5856aa8c302f4176545f8d1e099c19282dea8bb0ef41f8545ba036384422f9024a8b3375c7da845f1f6d515e7d38fb90cda3f02a2ac8c9218e0d5296fd2df0105514e38985fd0f4520d638d88349d130b54744545184ce188aa27c0a1013a15f29dfd3bf0b9d51362aa941a8dd71baca25c87b0a15512604d802b003602740a481e2a88f04fca22c357105e238439454438136006c04f802d04ee0bbaa20c09b013e0bb2a1fc8a5105550f61a18356a867026c04e9432a87704ec0f154398e1a1caaa1bc0a10136138424c54358bee1872a19c23903c150c62a3942f89d61432a16c50d06ae50ae417887ca85308c41d054278136027c1775425807601fa320c6410e01508e3be941aa8430e64a0d51bb8136027c8dd52b18142027c958436b86d61e84470541f8b4e17b2a0ec58b0ad948de050809d246d506e38b873aa833230447d541786721042508ca110a15505635386d4a8271c5c2ac87810e75504618882550539503e8888150a81b0c2ca0250fd8e7a1a3434990fca817096c12e8700a8131c0412e83b4a80f025c17a9188a80b093414e478980ce09043c45403895a106c31b8452a80318dc22853ffa656122a9fec099095622629fdc30303f645629fcc0f501fe35729fbc17b02ad4fd62e08598a7e7199416553f18e1e1d5a9f7c11327db080407653eb82264fa610180eca7cf10041fc8ff4a0a70fc44218845104e236482948f591ea23529f2c5f720c94f8e831872aa7ab01b49ea53e18bee18829efd3b701da02741da53d7a7ae0e8a9eed19920a94f5e38b820127ad4f6e97e844aa7b3397c0bd8e44a7af08f42aa877f07361cea9eac0710a794f4e08a81071cb93afe17b82fb1d7d4f462b38474a79f016c0a453cd8f6202928d2c247014a469415b53cb83e204840df53c9861a0cfa9e3c4ad0cda0c0407b80a70f62202c4248477002a0aea9e2d1e309a54f0e3d980a6a783211c44453bf912e23a29dec0fd094244629ddcfab1f9e03ec2569118a77319b434f53b7813e) (ReplayFast.packedGroup 6 0x640d3819f20723dc42218dad80da01c478e81eb00de3f543158f9d054e476c3d2913902a6055c005812106ca4404799903305fa0eac7f44da18a86070403580711c6236b426684cf1c5e36840b781a7035a35fc6df806b00e201b46cb81eb023a01bc6ee80e501c2446418282fd060638cc6f58e150ed216e42af83ab28fe36926d6c06b00e2318407280e1013202547158da50aee16e46d1c7770e99368603581c100e219742ae8e2e9b3f02f424e47998f32114a507c3f90479263e0d3855c8383133c266846329721e143608777131e073c0e0495f835a08f20e0c4cf099a1184231845b29721e143bb86c10d9e263c2af865d01ca0384037806d00d64cac91c8a0f12be376c6ca8e291b460c140e04a0f81c2038c037806d00d6366c6f194f71b561c9447b83e91c3507060308095024207c40e0495f80de01b403580290032110c2ae8491090a196c315816f05e2257c5078d8f1b42379c6ea809503e20bec88d4a0f80d6367c31b8e011ada36bc17b80932841257e5078a1312be1cfc6cec5850e5e1a348cc498f81ca0384037806d00d6018401485b91bca367472183050c6e263c6d6809503e21f1c42c883f0d3a199424594031c71263e07280e10b7201ac0378de51c8618dc038806d1be23874a5a853f0e4a1c844c754b580e201bc03686f70df61bfc32c8391131d37c6070806b00de37947218637060a0394071807100da00a41d583e91be20d743928247290614fc3fd86fb296a1a0c2458e38a973116c23184cd099e1974035930b1c0a389c035845b00da118c6ca84611c4a1574848816f034e14746de8d7d03d604748b687d10fae1f4c42f888f0fe252e42af947f1b4615dc71094c9883611d2a5cc06b00da36540f5806f1bb6039407085b90e9e535c10d8f5f07d6384c92e8e29060a514631b86a0a84307c488d539989d6142c439887f24a615b2985c029003244969a284429ebf01841b28303120e450a7aac8d71e7b209c1aa4dcb86ca44fa49dc0e101a605bc11e898a90a701ac04980991ac612447044731860a0bdc70886c51be5197649d865d0e721cc4038806b005200644298dcb1c0d214e03580290032118c22d926f1c091cc632e8f3d0cba1cc439c806f00da214c1a4838c90a703844f580d302de08f432e8739127601c4037806d00d6018448494e3130a3d5c7a08db91dd23d74251836501fa053c7aa925d1ebe0c14429504d8b0a173a7bcc015000e47ca79ec55912313bbe34794509b97118c23486610886404a4f5c78113d535f60388d7d08c611a47674d7d80e201ac6bf845b1af9262e036806b29e125d62c08758829b053c0a69124926f118c234901292671e94427844a922f4c2c053465d922e250c48c8661126e24cc32e8dcb00de006401394ef04ee25d4a858f7f08020aac7d84975854e0aa479e84011f1524de48b893e9267250c32e89171b9624cc48c80e101a608f400c80272a160a9ca5c8f3c92670384069823d00da009400c890f29d23bbc0b989748cbb245c4a18dcb01c2034c0358e3f29f2197411e94e31b8919760358025003219744878933029204fc6c2465da1d201bc0358de300da366c00c80270cba09dc6e982a51bfe0fdc70d836512ce09a44c54917928601ac6e5893b00e2411ca7c8f79273243a4038806f00da118c8268f1d1faa0fe448b903300fa0d9449b4f7981c2034c038806f0032009c11e942108c63acc7ea8f79121d5086038806b273300a400c8e2f08b649bc712504d80e201bc2318eb3122e3f52823c07100d638fc23190469d6701c403684631e3a05dc7b8497582923aca4a1cdcb12764f54a7c839712ea19844a1893f00e201ac01480190872110c7128463207127ee8ed87a5051222624bac07100de006401389fb12ea118c7ea8f798cc20a9c13b8f9c92eb01bc0358019004e378c33082771ba6197c4ba49fb8cc201bc00c802704ee27ec7bf896b04d226ea6e5d04d1b961e04a1095069b97372ca83871901c60384037806d072e1cec1c3838d0eea0e9c9cc4dcb9b9624ec038806b0052006433089fb08c211b423384431c3d372e49d807100de00a400c89451b963de47db839b136e172c7a2819f1d76141c7e2926f8cc2110a7bcc4a301fa2514038806d130a540c38b853b09e613a4330896b00de00a400c802704ee26ec221926f04d23de497fc41525fd372e49d894500de01ac00c80270cc225ac13b89bb04d2372a81ac07100de01ac6ee8f7b05563eb24a2c07100de01ac230846d1bb924eea6e94d129b624ec1cb9035128951c6038806d0a753ebe037806b1bc23df41558faea06b1c5c038806d0a761c5ca7b904d206a198432f94c9131251c44f454c98e2e53dc826865f206a19842a18985137e51c62d884e90032009c13b806f00520064221926f0a8625b44f2826908723de2937c71312d626ec4d8834304d217d43a0926f06a941364a08543127d40d64fd865f0a8654024fdc65f2991197632e94c892eb25d4134898b050627ea4bac967050625d24a2d4d112760e5c0b794db29ba53f44a24fdfa87e0d524a2c06f00d60064013866104ee25146f18fd91efe1b44361803f28e23ec47ef82ab01f60bec826807e928b0064013866104ee197c0358945206a0a9ca87503580d6374c7d082a92a1125160388937128a0a2474e86c32a221b4481a95052009)))) (q (q (ReplayFast.packedGroup 6 0x35e46c2855d035a35cc0b7806b1b06374e036806b1ade07ac0378d7500e235fc03086d10d8635dc6c48ebf01fe12c431b889508a6003c0099118912b21548aa909f22b2002c8b646398a8616ec32e8a1300e201ac31c8e07131e38ba31cc54329da19741b78a130c7201bc03588951c16375c6e786c31c2218dc796865b297522560d38639142601ac6e9836f1c7a01bc6f1865d0032009c36182772a22196c79647dd8bee1a2c30e463994260dbc32e86390a8601ac2e9889511b21f740c38e7f1d9a38340d08db89d9b069c0cf8dc49cff415c49449058df61bd429d4639942618e432e86c30da239fc4c7806f00da01ac6eb8d931c2237cc12081eb096218dc15280ff120a52a273fca130c721b441b7865d0a8601bc0358de31bfe0a9473f463986de01ac31c85431c7918e6035836f1c1619744c74633a57637f20a6c2f700c21efc8c494a90f1a443431c8633024604941458797029a235439489289d2b02548ad4a139d9a284c32e898f1d29284e1b78f3308ca4d3c5094f738bea186a74ec0f900de01b47918fd920963e840bb81eb007e090403f91bd0f4a0fac8968e9d07de3d7e18191fe9d3b01bc7ec806d1e460bdc471828d06ba3a72509cf3308ca117c766836f0cba01bc0138f7f14263d7c7cb8f731f3318ac9864f97a0761b0c8204f7f80de009c32d930d1ee725247b8cf71054e0aac7ec86d11f613dc67bf8fa105521b447c54f5f88ca01bc31b8cfd0d9a3f62799c54306de01c48218d430d993cc69a8823c9e5f4d444af4f2da69e284a78fc82706b53b361b7865d1d9a150c0388ed50da23b0c0378ebb05523c7a794c48f1cb13c7e4a4872f11be225c2c285cc9d9b0dbc766495f81c2034c4af4ecd88ca117c76086cd1da201bc75e865d1c2a3adc1538e7e9d8300a400c87050886325a759c03b22653a561b78e951d92324c3664e959d2a3b040d08eb29d830dbc2a18d250d9a40aa759c65d0ab93a5632e806d1d2a05bc2a8855d1e1a05dc7ad4e9586de1974038806f00da01ac74a81b91252153c8108f0d1f7a40ac7ad845f03d603e480b86c30da212348178ff1205212c431b82a9083652ac2294e8f80e201bc036806108be01047db8f091eae0c1407c81eb00fe1e943d393130f66407424780a71d1d3aae80f845f20293a562a0836f00de01b401480191c72117c74a8d23205a3eec7858f59202a147428a80f903d6110c70a86251f1e1c048ed87a52272054c0ab812106ca3cbc1d4900e9d2b117c0378e950da23a6470a8fb51d4f0aa47f54e99a996533274ac36f0cba39fe9a789489c8752ac00784529c7301c4493901e9c6701c40378fb70da252f2493c0711a3e1b321b7c65d00e201bc036806b0052006426781c106de347c7038fb71e12408c23689372042249c763855d2102110c0b7851d0a2a3d5c312862b03d61c047c691db0f4a44e40a9815702420d9479683a92019249e1b78071038201ac703893700da3c24267813b02e6047471987a50f4e44e43d98e391d1e249c0d881d724b63cb2493c1c100d601c41b78e0700da3c240b989269c7301ac0388e07007a029a719c06b00e2381c0368f0902e601bc7db8e1da3b63e3470ac62b297537ae31582e704e9172689c815086df3684234846d038219741b7816f1bd617244c78eb28b93197407080d3047a10149a285c89c0340c447b8f309bd70dbc0b78da108da070432e807100da37ac0b9855d1e3937ae0e08da106de11b40b7865d00e2157476b4dad80e201b477581731d611726038802900321574221903886df3684234846d03821334267807100de01b40148019004e1724493836f088640e46be8f131f8a06b408e8f6502a61f4484f87b30f56476c8848f971fee36b413a436f86de11a4236807100de01b400c8027207235f47898fc5035a04747b281530fa2427c3d987ab23b644247cb8ff704e236b616682e711a63a521b7c46d0e0a1974038806f00da18ac6d681ad06de3be47a28ebb007a04740a9909f0f5601fc95d90348807100c3a6436f835a18ac312870500e201b41b78ea71dd63c7c778851d0a2a0a9c8ed87010f4a1f846f58f0f0752494c7734deb80c207b4181890511310dbe0d687050c2a01c40308deb1c020b3470a91db1f3e3ce475a851d0a2a0474884870102a63e1c3e887b311a60dbc73f8f950922379404c8f9886df0dbc1fb839c9c2b01c403087a50f4e44e43fb916d02ae002c0028011023a226475a828104d9380607180d300e238043d291db1e723ad48848f87067e0e4c1fb8f5f1f2938060388061227245b40ab800b023a04841b288991d563b3417e83ab1d8137ae0d6807103ee07c40f58f631e523dcc28e851507521c026d6c07100de01b40358f1d1faa3b5c0d98f9d007a04748ed87a50f4e44e43d9916d03e23ccc0eb80a71d31249e234846d03821334267865d00e224a439788d711ba235446f88a1115e416444b85850b9e249c491855d1b5a40e2493cdeb124a249c34886ad125a37c638487549bd71c2c2fa863f0c3e36be153890e924f01c403787210cb217cc304861b0d16249a489c4850d0117266d0846908da070426684cf0cba04ec6d789290e5e235c46a88df104e21d482c88970b92173c2c0891d12260d5c1a09347039e0ec42d883b921de24b22e4c13b0b92144a6f2c3650606450a6d7c0710052) (q (ReplayFast.packedGroup 6 0x3a8c0fc84a501fa01846bd90178f8e3d6643884d49d9322442ca4ec780de01c475d82f7060a3b0c3628eda9af701c404980991cb212447694c5b883a27be71f900a8ebf402c3af863913dd1d7e038841d2016107c036848d1c7e3a8c76981f9095601c471f84931cb21ce403580711afe024c0368ea300de3aec030855d02de3f6c3688ec2883b18e4366841c8e6b20bc1ad441d80d6402c20f806f00da01846bd84af083a3b247058f0b1f7607e470a90171f1e53047ac803f054e03e403f87a5109e44e40ab81530016004c4fd8452883b107c6bd801900d6402c01284631af2405c6dc81010b8a10742ab8148883b01ac80b8db900da364c0fc8853095e18e43a6806b00da364c62d806f1bae150403087350aba27cc0b7841d1bca38444668e030ebe27e26bdd00b083e01c4763901f202e3d5c2e28d7aa02f0684a764d7b80d601c470394d31af63d5a807c6ff0df214fa805c41f1fff161c9ea4ffd8e5643b41ab4fe981c603843c3877907d13f6e07d82a905ee3f5644c91190f4a001403f4f3380e23ccc7bdcf7b08ca118c8154f7ba04211b480f4ee59a8611ac69a49cd9a8217662348d34883f3b9420f89cd0bb23dea7e5c24704f53ec6943807e9f331a3c135835b287e188a7bdc45f08ca4da46d7c6391a71107e20f89cd0bb23b943c1807100da009c7bd89451f6211ac2369037203e3c6c7cc817b0be23e6c0cf8dae9f6301c46a1874c9f3f0bf48ae4f9d854e4b3a7bdc4e113993a167b880fb00e201bc7bd8e85007e3e5e16a8f7f91a646d403f4f71863e0aa481a4f5da016412a772c5d9139a3b947ae878300d601c4630874c9ebb01ac7ae8c6726d13d7623087831eb93d9e47a918c9ebb01ac632874c9e6701c40358e071c1a11847054ee5939a17649ea85dd26163b943a64f2d85ee090416a80a9014a11243da87fd05193b96038806b18ce318422e8c5e9dc30a94a5446398052006438284428bb318e420f806b0bb238fc70745d9883e273431c806b0bb253b40d38c590e993b7e0e794a49d9b1c7ca6b4e398b0650ba31cc9cd083e18e422f8469086601c471c85d71d9938e60388025003239fc7554639939a107c31c80710052006471c85d70bb23b7c0d391251dc135ee07c807100de01b42318f091f6e07ac70a8d7b1f193b8649b90149dbf53b420f4ed99eca118c7b34e399c7253b40d381a11eb93b5e81e85e51ed13b3671f90229c7301c401280191c72408c73fc1a7029138e66c284631c72178c73f4ea78da23ffa73fd30b203238fe0d394ec9c7303e4037806d207a3c947ed81eb1c2a35ec7d14d85804a00640b78148939b18e432e89f31c7236142a08e3f13d21c2c39488d7104e21d44e6845f0a82143c374835712d9273632e8d85083e263c31c865d13e638fc4f48d850a821c2c39488d520b2235c43a8e3900de01ac6eb8e0f0c6e38443618e0b08b6144c2c18755139a16c44fc4e3f8052006473f8639083e38e46c28e3f00de01ac7538dd71c0a116c70586d10cb637cc4a082a52976373a753cd850cba263c20f4e3f8052006471f8e7f8cb6110a71fc45f08c601c4037894100fa247c0d38eab1f6a1b447534d859c7218e432e89f300de01ac2a48e7f1bc63614712845b087238f476689e49b0b01bc31c865d13e615240358e7f1bc601b46cd8e3f00e210cc39788d711aa21d482c85130a1e160c27486db139a16c429d89f90e4a361486c4ecd8d86196ca8889e89cff18e432e89f30a9238e42318e7f1c2a3b326b8cd711f413b360378ecc9cff117c231806f20763f2c3688d871ff938e631c865d13e6107c038806f00d639fc2a48e391c5e3f5481c846920861b446c390049c731974038806b0aba069c70389371c7139fe31c841f1dae132c32e89f300e201ac01385491db239fc4a24ed980e201bc4c78fb71c2a52fc4a04ed78c7219744f9841f0a923b5c4c78e389daf01c40358e2f00de009c7cc8ecd9ee2250275fc6dd06ad3ad646b8827287939fe7178f991ae2154a4a2c07100de3f544a28fd28aa73e742368f9a883f18e420f80710aa63b5473f807100d635fc6be806f1d7638546b88eb49cff107c038806b1afe154c76a846d1dae03f46be8ed900da3a8c0378ebb0c72176c75881eb02ee385475a8d7ba50e476a2a9c41f00e23264366441f883e117c31c85531af63b043664d87855225026bdc45f08c635ec7684d8586ca26226bdcd7b1c2a3ada6bdc06f1d7a35c615389408aa7107c22f846508c63b042a98ee51dc227be2f1874c8aa73b042a98e7f1dbd154e7609078883f01ac6c3841f0cba15546c284611d7e360a20fc63900d6361c20f89ef121605bc0378d7500da35bc6248d7900c200a400c824b0aa6360c6be84a308c2361484884430a2a14746b986250e0207ac0808de5223635ec1d48d7093df01b403589ef0aae06ca2a9c16f00d601bc6ba807100da1b0c6e98d891ae618dc0d689e90e42196437d853a883f01ac20f84611b063afc48f855313e53afe0358c4920f1107e0358c491b0a107c73fc5d90e99107e035855d1b09092e035806f1aea0c1417b8d890d8a35da124c24b04921e5a20ec637060a45648aa84530026107c20e913d06ce0d8c509c7290f2e23524f7c5db0bbe36142308d828be710cc2f986250c1227944f7868b0c3518e603585bb06de284c32e85430c72) (ReplayFast.packedGroup 6 0x40e423490429bbb07dc7af4dada4e6257a6b7c0711ade36b47a88071199a4aea6d6c0771ade11bc038806d1dd6047409d8dad00de3d1488487a522724bc47b187a70fee1ecc07d803d00c237747b78df91eca10d40538d891cea3d2c8e28f390f1202642478f6c9bf301c424980a71ce9377603780711e8a0aa40148019099611a476c8e1508863ce430a824104da0b3c7a583ab03bd35be03b846f00e201bc03680f902fa37746b78df9019607ac77c8f1b1e0236948848f590f5d37e6237807702fa01c4037806d1bf23f4c78d90031c5704746fe4df988de01dc0be80f9007a01c403784691b4a08743f8916f00fe36fc6fc91091c2a3f126fcc0711c2a3fda6b7c46f01f201dc01e80710276038c037806d1c5636947188d1f1f6e3c246fc81eb1ade0794a5f9319234538c603b813b01c6034c71883f71c8536962dd8da49c6301dc2378e2b08d238fc719811d1c620fac09d80e301a6390e9c8833e9c7f01c40378cf7257538ce038806d19624aea718c17d007a01c40f591ad237a0d9415390311c2a3e52715cddd08de01dc03780711fa61b14822830500da01c478d806f1fa605f407c803d0032009c70091db1f3609c416682e705c23a5c8d28fe69c03047492a4dfda4aa44226fccddd08de01dc0be813b00e201b4035901f0362369448f4ddd9bba07ac036807119621b326eec46f00ee37744f7817d00e201b4030848f0d9a32c469f80990da21b0c6878d47095a3f6a6eec07100de33dc3664dd3823a054a6dfcf7100e240d41538f869b2f047490e4d9580e20064013930519c511be038806b00ee3184703846f1b7e36546cb86cd1c59365e2dd806b00e201b46cb81eb023a05c48b687d30fe2040410e4d9580d601c40368d9700ee381c2378dbf03d604740b8916d0fa61fc46ca8e2d020208746d2c5c506dd3656035807118c21b326c4c097048e1e326c1c0431ae703cc053446f80e201ac2378e2f18c235cc7974d7b880a1d326b9c07100d611bc71781ad0e7208e41d249438bc24f52237c07100d6141c70f85490a8601b46cb8175023a11bc4a189ef827607924a1c54100d601c4630874d080a3ffc07080d300e201ac71885e1047a250c4f9446f80de01c40358ddd00da365c6308491092638ac716809909424aec6fc82f7020644640f581f11b7e075c6d2441d8d1a4c8203bd00b083a11bc03b89ef00d61ce48488d7b1ae6374c0b7855c93df01dc20e806b124f31643664077883a01dc038806b124e381c702845b1c15249e03b841d13de249a6c0c07100d636f46e1845b1b7d35fe22d8de09ad335a422d8d649afb37dc22d8dfc88df107403b807100d611bc62c8e071c0a116c3668e0a9aef01b40358d9508b63662237c077083a402c237874d0bc638fc493c06b1afa360a237c06b004a006473f8c48883f0d740ab441da01601c4037841d083e3edc71f8eba883f11bc020841d2016107c0388d77124e17942f18d7f03de36046c2cd1f0e99360607c85bb00e201b471f8ea30da23b0c1548d6e9aff01c47588e3f1ead249e6bb841d201635fc4938071212235ec7584927883a249a6bfcd7708de010420e900b083e01c41098d7f1c66534c3618e8f204935fe0f780f900e201b40308d7b1d4605dc76386c30da23b6c76184b3055201fc3d293fd11323b4c0498f289af7069c9544d7788de11a420e900b00e2407c71f8ed49aeb0d944714d6f82ee3ec262dc2d5014911be20e80772016107c03890131d9e34d42378d6f18b649cc7b24c5b80e2404c81b84a51d9e069c0368f1302ee316a6b7c071206e129407e81a700da3c4c6b78ed90b8a05dc48f4d6f80e201bc7e2806d1e260384069823d07f20754700446f80e201dc20e901320163b3c0d392a900ee1074038806d1e26402c2f28f6502ee132c8098ecf034e1504237873910b624a464ec8dd0e5d107620e816f08c6117c03b8d6f193a107422f8077201601b42f28d751d4205dc7574d759b0a107264ec41d02de118c22f807720164aa40388eab1a3a1b3220ec46308be107c2578077201601c4037806b00c210740fc8c9d1d563ed436186d128b63fac31b80fb0552390c7ed4c9da01601dc22f84631aea069c64e4d75a01601dc22f8463255213846b7d4ed1da1327676086cd1da1316e0fc85410b761554494872f11ae21d428784ef09d61d7e8b6859511221f6220ec06d1e0e3c5475081a70e72100e270855c80ef10748058025003239fc03b428780da01ac0f781f91b15092e037806b1bc204046d9414d908e0fba03bc24b083e1d7c257841d0c72402c2a0806f00da316c39c86cd1d4a3af464e81f9080639742488edd08364aec762809905ee0aa407d80611fb645640b7807722aa05342298011050e44f2201c6390d9a00ec0788d6f1d8a100c0378ebd01c6034c030833f0d8a0b347718305015135be078803b00de3af40308019004e0aa417b8f2d01523adc166862b04e9316e03584af00da360c6b78d7b091a124c0fc8d811ab601ac0378d7500c21b0c3688d891aee500c8aa948c8497107c3af84af083a402c035846318b6092c2dd85c5212235ca125c06b1af6092c0368d6f03f2018480b81011ae642442f393449af7024c04c8d5b0922360262dc0290032110a3afc41d2016107c038875f18b63b546bd85bb0b8a42447584d7b80e201ac6bf8ec700da))) (q (ReplayFast.packedGroup 6 0x214c4838029003249ba483c06b027601b42f9892890a715241b345f3846606ca1b7c07706ce01e41b785df0bbb01c4036853d0b0e19742a1854913e50dbe0ba813b00e201b403581b30a7a161c2f985dd26160dba2f9c91f0cba153c494436f88ba01bc0358ddb0a9224a432f89250c6e1b0c714436780ee047403c806b06de0d9c6e281eb0be6128c2548e3d22da38dc3e8848d0f6638940258d73091e35aa2f9c36f00d601dc09d806d06ce06cc4818dc500de378c2f9835d06ca386c429806b00ee04ec03681b31b8a38f46d2891f1fd217c2429c1eb00de01ac6f1811d0da237fc3b3c2f70e6303fc88c45f3920607ac035811d00c2249c89f810101fe543471e436786ce01e42f9892700ee04741b7806b1c7a128c3b38853223203840358077038204741b780790be638f425189071c361cc4071893b06ba0fa463381f9208e1d843a6493b838201e42f9806b1c7a01dc08e836f09461cc442989070ece249c1098c6700de378c030913f03f2368432e899f13e64aec4b689411bfe0a94829492780de01ac6f182f7060a37fc3628e4090a701ac6338852920f01ac3b38c6700de378c030830306ca07dc89f885382064aec6ff4767812602546b581d71b551cc6037806b1bc6018420083f91bfe386c17b810306ca07dc89f89030726241a2f9c06b18ce1b321b7c06b00ee05c46e2816f18ce070407080d306de35ec11e436f80d601dc0b88dc506cf01ac63389430e99070603b806b03820d9c1b7817302ea38321b7c36700f201b40358d9308ca3c321b3c077027607044c5816f00d601e4036836f1b2632b4231836729d50dbe03581c100ee05cc62c813b13160dbc939893a86df070403b806b02e631649a8436781c2034c2f28f30838301e403b806d00d60064013836f1b2604744938e0b08b6128c70281c103f20d9c6f985f3008601246b18deb1b9d17ce2f9806b06de01dc0368d93023a249c70580790946116c70281c103f236143e8806f1bae018470a8dcf04821e3420d8e090922358c07b8731223117ce1b7806b00f2249c705845b10a638121b3c06b00da364c0378dd705ee040c4299118838335bc1b7806b00f2249c705845b1c0a3ccc2a0806f1bae01c40368e0f0bb6070432e89f306ce26241c383b91ece27e43b487671c220e3431b86fd0cb227a21b3c65d13e601ac707806d1b2601bc6eb807106ca0d9c7018f670e5227e446b87690ece2284708863713d217cc32c4d859ade0dbc0358079124e382c22d8e051e66150403b806d1b2604740378dd700e24bc470184051c1e176c0e0865d13e63d9c4fc87690ece384431b89e90cb21bf42f9838d114a262446e83670e5135be1b7806b124e382c03b806d1b2604746dc81eb0202369490e806b00da364c0f587f10439249e035836f124d0a160218093023a07ac6b980f30f6a1ec43e9878f11320a140a849cd83d648b46b9436f86de03ec03c846308be27347f7895f1fd52736368807908c6348c95d436f80f2118c038806f06de27347558fbb23b635ba4e6c07706de01e422f806f139a3ed488486d11fd5273603b803d06de01fc3688e151d310dbe3d3836f139a361403b807908c61ecc01e8491014e3a426c2c07700f2118c0368f0b023a01bc7dd87a5007a409c04c841b0f1235be70a8f8e939b257c1b7494583d624de08e916c88df07bc10e440583f245b21b7c07908be01bc7da8463202a1eb441187a510ba44b4071807100d6009c36186d128b63fac258863705f60aa4195915d0d3a0b349f98fe280f301c423780791a3e0dbc49b86cd203d0dbe03c80711ade10141b785e71b090dbe03c846f00ee01b40388f0902e604741b7902303f245b4237807900e201dc0368f0902e6257c80f80fd00de3edc84f87ab1c390dbe03c80711ade01b4784840512be407c2a0806f1f6e161c32e836f13e625144e683b906ca0e1c4c449cd80e23fb4109900d07fa267c1f991a10e5d2516237807100f2257c80f858706de01bc6c38fb6880b11bc03880791a3e1b347bd407988de01c471889cd00f21014802846d12be400a2a9c03d2785101603c89cd0c7235bc03b846f00e203ec6d6817312be251415482f71c2a154c967835d0e9a10149014dad80e201b478e846d1e36257e31c86cc80f3273403b846f1ade38c4038806d0e7238546df895f02e601e47808ef11b5a3c3c7198e651bf2075c08f8ee69c6701b4038806f02e63be40d6803d04820bdc8a58c5b07d61ed43fe828b06ba0e7a6fcc06d00e201bc77c82f70c7238fc78d806103ae37e477387e7012a07cc06784a109223c626fcc06d00e2075c9538ee69b5b18e41fc8dac92bf11bc03b8d6f1c6201c44e68e151b7e1ce40d6803d00da37e407e807f0f4a44e472194c31e02047497893e71fea257c71985db06ba401c0fc81509c8701c470a87391c6200f4037806d1df23eb408e806d00e201bc77c80fd035a240c0308dbf00fe1e9489c8e431f860be40fb889909423a142488fd09c8701b4038806f1df206b41fc8e3312be0d742ed815103f23f5a719c3f9073d37e62378d6f00e2273431c8e3f035a38c40378fd32986400a4e6cd6f08de01c47198df9212211bc0388d6f1c6637e44e692728bbf177c9ea4e3380e238cc3664e3f8bca3cba719d2ab1dc938c603892bb0c721b444e64df99bf211b423590369bf3) (q (ReplayFast.packedGroup 6 0x1ac00b824b1b663694035806f035a36cc0f5816f0be5005e1b3855700f201dc0e0836706c60a1422385df094606b40b78541023a01842ac801703d604046d2916d121627cc3e98de522321fc417b82230c671e743974017894618e408e80e501c601ac0308dc10132106c70a92bb1b6236dc024824102060bdc00b911910b221940fc81f72806114c23b8dc71b76372431786652921177e0d6816f00d6177c32e86331b8519762ef8433035a05bc36880430a820474037806b0cba36cc6ef81eb01e635cc254841b0fde1ed43d885850fa61f844248405273211d232ec043014601ac3198db71b824fe49e18851280624ea319c043023a27322efc1ad02de0474037806b0bbe124c6b38d5d1abe026425486d10ece35822efc639035a01ac6e1863300d638d4254809900de37840b78926888f0a142488367038206b44f78076850b0d8c1b381c1035a05bc03b811d00f201ac2ef84470cba1f2442981eb091e0a146b2922d1b050a1624781eb023a01ac20a804b050a12c43c487b31ae61b0c6b64285891e07ac037806b050a357c6b082f701fe5382142c1eb00de01ac03080f3050a53846ea82fb1249250637886ed0a7d24ee3618dc8924b1b0c6f347c980f20d9c1b184470cba177c0e081ad02de01dc08e806f00d601843e489250952106c49d8ddb1b7a37dc70982f703d603fc6e5493b823a01bc0358061009624ec6d98db71b760bdc0fb92f106ca44fc3e893f90f1a36241208db5238a36c249dc04b023a01bc035806103d624ec6fa8dd525e20d9418187d1227e1e346c480f3048237a46b091c51b9924ee08e806f00d6249c6ec82f90e61249e08e8766924b01bc03580611b82377c6fd8e1703d603fc17b8365227e12c43618e3a8f9301e41b38363038206b40b78077023a01bc03580610f9237046ef8e2103d6105402587890fc636246f683ab2796369a3b3c1eb0ecd1cc60f58730923f09c431647c980f207041b38363088e19742ef81ad02de01dc08e806b10a607ac48f87c901fe315c366491f80de01ac3668c5305ee315a429c06b189e1b323e4c4a92231197632e809900d6123c63186cc8cbb024c0358c470d99111e03c836300d6177c6be8367038206b46c080ff03d605bc03b811d0cba445c03583ed1c3236a40358e23009610540f58447023a01843c487b31b121e346f782411ba235cc8e28d688f131f448b6465d80f20d8c03585df1afa0d9c0e081ad1b0203fc0f5816f00ee36942f9c21d03d604748d545df80d60d8c2ef8c5f2575177e03c806b06c61b4422d8c652575154e8508452888f01bc0358d7f1bb50d8e1b381c1035a01e422f85df06c6111c2498ccb0d99111e1b185df00f2117c03b803d06ce07040d6816f00de111c7a18e711c2a03c479a86d11e7e0aac7cb44478bbe1b441b185df06ce07040d6807900ee17cc22380f101f639ca223c48d035a05bc2a9803d023a39cc2238e151e6d154e01e811d22121e942a98e771c2a026420d87891cdd154e88485530f4d17ce1b1807908be01dc1b381c1035a05bc08e8f4f0e72442415482f70f4a44e442e8949080a4bc47b38f691ec225343b48f6b096251421b1c0f90bbe01e422f8077007a05bc2f98e2b0cba1b44247849303d601dc08e807900c23fe436180990952106c8008305227e1efc44c836506c61e3412087c88cbb38ac22f803d023a214c3688e8d0cba111c7c248539c5603e401e8dd30fa2427c3d987ab1ae6476c3688e151cf51f3e0f5811d0f9e101475345f38bbe01e422f807702de07ac07c803d0be6257c429490781260264743485380de018474186c30da2024c6b98fcf1f561ec425882fb113117ce0f5811d00de124c2478cf51f8e1b0c95d80991f9e3eac17d93ba8bbf01e4231845f00ee00f41b381c1035a05bc037836f0bbe03e42f98fc91c0201fc95d8e151f5d17ce07c845f08c60dbc71588531c02476c2f9485388be118c1b7811d1c2a4aec6fe8ffa8cbb03e401e8019004e374c3e887b3249202922f9d2bb1f11177e22f846306de00f408e807100de3b647a385df1cf238542238f3a8bbf177c70a8f3a8bbf01bc7a3803d00c2090424892bb1eea3d4c04c841b275e4422223c241054e024c07891db0f4a44e4896878922da111c064828c8ba721d4285436f8c7234da1b3c077027601b4035836f0be601e41b3846308ca117c2e98daf00ee177c95d90088bbf01bc7ec81732985174e1b7807706ce05cc03c845f007a119408e813b00de01b403580610bbe06cc4818fff0ba6169c2ce892d123a13ac39e85830a1621cc43f856b0ada12a420d81f122da1f443ec87e30f1a2164229870f0492494c7a445d380f2119422f903f091a124c2e945df8bbe0dba2e9c07908c601dc01e846500de3f7474d90491eba024c20d91090f4a1e2470a8fa486df3ffc03c836f10a60d9c232845f1b5e01dc0b98463023a070409d806f00da01ac32e89290366084c2e9889b108e241c7ec891f13564aec80491090f4a44e497883f0923f01bc7ec840120120aa44a4490788ca117c6d786cc90a727cc7ff865c86df01e41b3846508be36bc366836700f2118c22f846500e201b481d853d0b0e3854429872f11be238444b884706dd214e0378fd91c2a35c21b7c06f1fb23e841538e9d0ba50d9e1b385dd00f20d9c22e846100d60dbc711807702ea) (ReplayFast.packedGroup 6 0x3ad482a4e27a66a4152650c8d9231932566508c950ea6328a710c1fd01d9387619c890a9c37110424e4e1984c20d6a70bc8bb1c2b235c8c64e1380ca450a486c73f1219383e1c9838692d7005c4b54e0b8a8615145fe4e098a8615146fa8bfc9c0b150c2a28c029c0710e46c74e018c560bc26ffc8751166142c37286749bfb144ca15835a92e725cc6fa89789bf7093c13b4df58e7e1a2c6fa4df98a1a37de37483569beb17dc4864def8e7a37b638493209bd746643974de9a6a6379e82a8b529bc70e746924de18a8615145b14ddf8e7a1cfc5c54ddb8a8a151c5294dd981fa5272431c4ad10c5375610692ec9ba707cc893480d83e62032493c0fd124d1fde26087f6888f03cc2234dd181fa52c26e6c0932919372e03393fa9b9303e49074dc7894a4fd26e2c2ff0791370e18192dc9b83129c8a84dbf81fa44d2496c09b125936f608992e89b13019c6c44dbb8b0650c26dbc1f5291136d6345946c9b6708cc9c44db1896250026d7c0f7014d36b618693ee9b571de4a0f4da98b024d626d3c2ff056d3696080905c9b4303fc82d48f3860223ca477c03b11dd366e2c0908698b7095c62d491d80be2472481c4a1120536660d587b88f1308243c44d918f0a505a6c7c68b27c136361de88c69b17083c92e4d878b064d72475c06511d53616087808a9b0303c44694d658ef635921b7c64506dd35fe3bf944c8e371ddc38d4d7d809a51f21ccc399282535ee3ba90d29aef18dc3c54d73898e0c540764d718df20eba6b7c26b05b935b609d835a9ad708e42f74d69849a0a6a6b3c349071135961ea948e9ac7099c347938a9ac30c2c150480584ce1a3c157938b114220126afc031003a09da3e0c7c10006003c9ed4d5d8e3a4ab262dc371053d27e6126829e93e722644f7c00f089527a637f838c939b444404049ab87f24f5a4cfc2cf24791e2e7bc878a9317131c10787690b712626123948292db1de43b7495f9d5a38324a6cead1b263ab40bc8db89293045c08985ea92870ed417090b092771c94297838c8f9300ec3e4492d80d60414846492788da4a6a492c7d502ad248e120830305152476170890f8c56093c13a40a981ee129c054460d8c1a00da2efc7090bbd242e3c286d49207105c23a48538c92525a3fbc67d27fd1fbe2d293328f9f095485e47c981e23dfa3dcc10d011d1e2625f85770b711d9e097917e8ec3183c24186808ebf044c9b4823c8c7300840a4461b84160fa22f1c24d0545177616182e88b2b08c43bd840c86df1bd437786fb21f60c2c14e436788ce03dc25194a322aa21ac2a384d0850f105425192eb0f6a09b68aa844a8497014c8954249821e023a0e0c3430f4501e62fa872b11ae228440087430c3501de31b949e802f01bc036807700f2005c0e0824908ca00f422f84631dfa3c5c79184930da239a478280f105521b0c79386371c2a3bd462d87b929410926036806b1b3611846cc85dd27aa01b40358c4b20f10706036806b002e070403c824b049209b48488d8a84db117c1b386cd08be118c1b3806d1e5e3bb2124c24b002e01e403b813b042609b40f2845f06ce1b3422f836702fa03e4231806d01ca0384037806104923bec24892bb0e9a3c8478180990952106c17b91090f4a212444c847503da07bc2af8f111e4a1d842dc426d80d6005c036806f1b1e312c12581c100f209b46cc84a31b4a1ce495d89f31b220bdc3a6890b0202084c0308777202e27e414381ed1ecd09b6035806d04d90a1616680a48497005c03c824b050a117c366836780da18e46574285849601b4035801704db312c366424b802e092c036806b00f209241368e151b1909b6036801700d6092c03c82490c7201dc2ab92bb1b2201bc6c782a529fe243a125c079002e092431c806d00ee04ec071806f00520064013803d08c63bec1428eed29be03e42218e150c2a3bcc153824123b61e943d388490f661fdc6b9826d1cce0b3495d84911e063c8416784a9083611dc9f98efe849301b46bb845f08c63c5200bc07900e20d9c125824908be118c2f1801706de3b642ed8ed703f216521b7c0790492117c231824b0bc60dbc0378fc900ee05cc71592bb1ff5005e1b381c10e72005c2ae45e3802e0d9c0e085e31c7e1794381855c8bc7005c1b381c12552005c03b824902e6240c03c845f04960d9c03785bb0bae178c0f580f90b2a3f3471587ce8b2b16ec03b824902e601e422f801706ce150408e84af080a1f642aa8891125216542e9872e8bc701bc0308f691e8607e425786d11fb63d3a124c01706ce01dc0e0806b049205c4954875f0bca178c627874c8ebf01dc0e08367002e092c1248171255201c40368d810bb62504125836700ee070400b824902e24aa49398d808493005c1b381c12552005c1b382490aaa24a2124c01704960d9c2a08077023a01e439788d710ea092422d84a30cba16ec035891d0b3a389c0fc875e84930d9c2a080170e5e237442d88d500ee240c08e807900de01ac0308471082a012c280843912461c143b3892d0e1209243668de084931cf482c82490f26427c20292f121b11d9e00b843912461c14926465d8b0613ac28545d391ae160c27585d28bbf43ac3aa444780861fba1b1c2411dc1092e00b83670382092c95442858bce4c2a125c63926d1005e03c807703820d9c1b18285088e177c26581ad00de))))) (q (q (q (ReplayFast.packedGroup 6 0x1df45ef4f898e4a059429c4f8789c217ba7c2c68b1d693dfe10983f49ef715246f74f7989c217a27bac3b9075d3dc65c6869317093dbe2a490548e2b1c543b54f6d914a51aa7b5c70b0e553da61358f6586860d527b1c5071b1d1cd639a87489ec31a3446788b71eb13d76135835a886300d401084309e9f03ac06c8f4e9eb317f4349866e9eaf045c19f4f55a0c215ea7a9c38d07d1285e50b87489ea30d241e583b09e9f0cfc79d44318862108c48f4f4d80da14fa7a5d43f06b13d262a28df9a85a37e27a2d06326a53d0e3848ec49e7f1a4c3ab4f3b896a130436a4f398df242ba79bc3df0e3e1dba6fbcdf70a213b1e7638b8a9ae335c43b74f358d1622ea799c7090e1e30d2798c017136d3cbe39f85f70d163cb684b861c9e530d0c7aa4f27835a0e3205dc0bb05d93c9639f85f70d1651d2791d123274a03b2790c2bf1d793c7624584dd09393c6e07483e89e331b6c86c4f17a63e173a78ac71d0e013c4e00b89c49337005c4cd4f11877a389a778c01713853b6615e802925ae1dbc24583a707c6108c9ef80b509ca127231cc0330c71380676c874d0d9e380276dcbe11dca2f4a704c0bd2722078409d81bd06ae1ba42b84a8b951604fc2a68e089d5f04fc1ab4e658e1239ba014c0291db5276e27a80368d8f0c7c1fa447ba68e25cc15f82bd017a0acc75e8eaf13b61b1c23d8e650e1202f42398ef11dca37fc787cee70a823bf4782c4e124853b9e2758ee69dfb15245f84e6f827e4642732c0bd08e613ac6fa8f01185213847348783046617a45438541027e3826a16919088f74d542398c951c8611cc778847b1bff1a2c98d447ba6aa02f42398dff184e39bc2708e690f0611ec6cf82330e9a2a1409f8443074a01746494dff89d6162c74e8883110221dc4498e091dfd32566fa8c3a8d8f0af472186c7057e3af41598f051e1e1c249aa80bd214e0acc2398e651cde1384734878301d211ec6cf823320c21d342f484330dda1bbc2a0853f0886198c9a9801d00ba196446b816d070637fc64a868b027e29ca732c0bd056611cc6fa8bc91812151477c872904c2235c4708e3105e2209c42386e9063e0d5c77e83f49c871b1c19c8e651c8600a42454f0f88e637d460c4f05a6aa11cc6fa8c1693b74d1c15e80bd1d5e0afc78289da9e1747043944f058d8e3af405e90a708e613ac7828e6f09c21e0c23d8d9f0bd210cc2a0850b088621cc02e887f03c63c1e0de93169e0b13ac05e847314323c0c3848ecf1dcd3c0e05e8c311e031514718872e943313ac9aa8473185e2864621858b28c63994441888711022f7c43b88ff112636345dc8ed11dff173c2868efd842604ec9c84ed18a82151c7688a8893b70af436380bd1d5e0afc75e935512e6276c60a8c21183e39943848ef51df230342708e690f061b54119874d05c23bee1d28cdc9df3151439488d71c62209c37483549deb09a45674ef189d602f40508473116a22e443b8887262e06f40f1813b0a2210cc6cf84b5091600a401980211de13bce38883bd0ead3bc60f181e102920454776c22701d91b1e05e80a10982122c01484231b3e139436380ed0e9a071c37981e104020ec2757ce671d0e39d41d5848b1d5e078c0f0803300423bae117814892e70afc75e89729dcf1ca446b88751102143498b813b037a078a771c6d90e513af6382874d017a4d443c18ed9087e3af476dc0e509153b6638280bd1cf13a3e7478b6c9d7b028421f8441091600dc06c80e90396078c0f08145047938c646b88df10ea225c9a54973857a02f4159847312e63b6476d8df51c622e049aa8b7f0e123b8c7328ee516e6138473487831b3e17a4119874d210629341d28b5f1d7a2aa2772c4eb1d3a220c440887711264d2a771c4730d2213047378b731d3a162c44388ff0ea93b6e23982b31db225cc15e8b7d1c623b6c23993551cca3a3c2708e690f06367c2f482330e9a420c52883a516c22aac75ec07d18b13a3e5c48b8b16ee3a3c2a28e9d1d7a10cc440813b112642ea732c0bd01420ce470e8e43091a139473281c701d93b6e05e847309824d547378e8f08722d82718c473056625cc0508edb1c613b86376876a9c631ddc7438e751c623b7689186d49db711cc15989730982122c2118d9f1c63399c73a8e309db32db46fa8b689daf1dec3b54ed58e421962769d0ed2319328665088fa9da3059429e4ecf8a8a15245fa4ec7877a2d3a762c545264137e639488d7104e21d46fc4ec39eaa1cba760c73d1c2d3afe6218c1f0e7a3aaa75ece9d09d615149ad4ebb8e123ade9b788b49d6b22ec46488d7218e3ac675f872a9d5f122c01493b69d5741a474e4ea79fde3d342e28ff29d4b305c27583f52782518a751cf1f11ad3a860b283e89d3b13aca314e9b89d6518c38493709d3300dc1a88e9789ee1c02746c4eb1d1a4c5a748c5410a793a3e5b68b7717122e2c275854528c63a36867850a9d0f4b5c3bb93409d0b0ee47b34e8389ee04e273fc58b1ecd39ee02f82769cef39dc6174e798d9a127273bc58b183d39d61f18e669ce7040c3de4e71804209da737c4e1261d39a63c185ee9ccf1ddc9a0876e9ccb4d4424e86f309ca4a8c1d84e4389ba13044854e4186264cec9db4e3f8a8a144a71dc05b05e138de85b872e91eb23d43944e358bfa1a4c33b4e33849e18b2718c4e5276d38ae02f849c9c53) (q (ReplayFast.packedGroup 6 0x13746cf814d184229f46214abba68e09bc50c8d6d0f0a1d2c9a3826f14322aec0a68e092542367a50cc5830b0a30320a6d3470846122c26080eb08e609bc58e80bd0052429c0508e0908f60c7c17782611abe017c01b834f21660ebc0de83b9164e286476d9317029a2222593cc1f181a1c2477c4b1d9fe63a3a55dd34704de30846218ff514fb13ac781497397123a6c5bb441d8a8610e4285426fa6aa09bc9b5841c921b1e0c486441d883a09bc3c1934709c22436734890d01d6036479d8239067d243601480a1261e1d340eb86f3076a0ec41158e40883b09bc3c19347083a25cc2708e690bd2084c48684c1017a4c3a486c541268e387436a831f121a1d1c2c18a7d182e2f3456885f704d20fd430e88a3108929f69a988d711c2228442383f517922aec2fb82690c3925ce20e826f0f064d1c4b987470b062da45b780bd09c212742f484330a823d14a35441d84de1e0c9a3841d12e61d1c2c18c1909c239a42f482330a8229e4569813f17de09a4310497384de1384486c47b1b3e02f421182ef0ea3017c221441d8f064d1c2398b710b061d3437984e112e6367c2f483b5086615040de8e8c84df4d1c3a8870504de4d44218848b0cb603a40758473121a10743a385830b0a302c6078ebb1eb11076239873f083a29f458e8b2b1ec230b258ec73f1d3a162c44388ff1d562ce4585c68d11d129f639f8b211ec2306a20ec47316161cfc85380a10e12107458e8e6f164e1a3446788e9116e221c7ac931714fa06f46f790c90a823a8429e4b278e122c9c70a85fd09d61cfc44088b310024c5c7e88e34976f0acc1da4b1d8e7e2c647b08c0a883b3a6c2a2841d0e122c0c58e85fd0d261ca446b88d51166416433b8ef30eae0acc57b83b927252c2e7f98b0b176e3a742c58e9b110e2e1447f8eaa976f1cfc5758f6116e92c2e39f8ae91ec22daa486c4310916196c07480eb0e7e02842398ff51f422c2c5a08c2318821a342fe88e9121a221c1599317037a390a585cff516162cee2a4854517f12c2e2398eb716161cfc99088e911ce1b64385870d110e22c433a8bb71dca4c5a585c4eb0e7e0284239868d16762c2c2fe870b1bf21ca409d88d71102200498b8353037a43240ef83b90426414a75bc73f16463074346870b264109be13787509d571a4c387875484df4d1c79080bd04de3af2752c4eb142135b69a38ebd08f602f4137c26f05dd284e1a18a1296a7099c83247e99eda21e428547519ada4d1c23987e916a63aac27585830e7e3adc7ec868b0bee3c946fa88e7056621fc2b593170ea206f47524eb789d6160c39f87091d363bf434585f71f0a23246f787a30a0e228c75b4efd964a1a3477e8dee9dff519c3d14eab88e63aac3a38585181e2c64604870904d64f92755ceab16423f5c7ec4eab8e7e1c24755868b0bee3e144648def09fa228c46085071d6f0d4c6c74eab963630243468c958a8a37ba5a9cff316a63ec439f8c951d562de264ac4eb1f621cfc3848e9b16e617dc48688e70f460acc43f83411e0d2d4e7f98fb10e7e2d9c7a18b6e8fd311cc5a98eb71fea1cfc3f48c3b16823254345826b0566232447390c710fe3d9498b8bbd037a4a923f4c4eb1fea1cfc77f868b1e4a37d47c288c911ce0c0409e88d910fe15ac98b84b303ea06fc3f4888f1ed61a8277fc73f166a30a4346854511ce4c8443f86d90e1a4c5c4868bb31dcb06f415992a49d6f3fd439f8c111846306459185450d1609ac3cd4b539fea1cfc7d88b8116e22e346fa8b5311ce0acc1a4887f1e0d3a967e787a29c874abc8644d6da68e35b419c9461057a390a704c47b28c135b639f934708e638247728eb71ada2f546138c0f0d16160c275847b1e4a239ca30887f063e3f4c2b54d6da68e11cc2c2847b017a5184177831f04c23cbc5ec8c171d4a3a7410988832722431c6b64eb7a68e11cc3848eff1e1e1d1c2c18c090bee3fdc1598eb71bfd3fde05e82ef04c24192787ceff268e11cc23d80bd05de098479787091e1e302277fc7090b0a11ec05e82ef04c23be62c28ef89dcb38249a384731fe63b945b78b7909d63a742c58883110221dc4498de11dfd3fce2c1858516cd3b96384934708e611ec05e82ef04c23fdc7728ff316e53fde5b48ff38d164f927f6c54916b9382639f934708e63fb47fa847b1fe6518461d8be318460c7c34588c91176239c863884310fe3dfc7044ff58b0616146084ff3a68e11ec05e82ef04c23fcc7978c289fe715147f9868b0e7e1e6a7f9cc1909d63c027f7c13f1bf13fb69a38b71171a2dec7f5c58309d602f47804fe9806a0b2a7e8c2b31fa13f9e0de83b29fc715145d34fdd96423a745954fd98e7e309c5998c170d1a3aaa7ebc26b1e5d3e1639f8f849fa71d4c8364f079e0e0ed27e8c1bd1f9f0d041da4a9d84d22a727e6c01f23393f261ee93b69f8f1c641ca83889f8b084c9984fc38bea1c2c8324fb18d161a345764faf8e561cbc385854516e93eb61928ea69f570ee486d441d8e7a10727d2d43f06b53e865bd8b8d0b0a377c57a8b7b17161a342a288c911b243c432d8b869f372eac7b48b2a89ff17dc39f83430e223d944158825114a1e5c27f8d8e9f2f09ac794cf2920a93e5639488d71142209c6c7850906b51076384841c9eab073c7aa4b5396a62dec3868ec58b0a3b12775c0b303c23bac0f14f8f8f0a) (ReplayFast.packedGroup 6 0x25346ed895f9502150c537480d9e1a257c7ad8e0d20563fc4817902100ca07ac07f846305f61f02149d3450cb61b0438286cd086218ac312809d088210fc0148499016607640eb8d7d05260e741d283490e4a059438081b30a2e13244068375200d20361a481c7013a097c1c88fcf07723bc400b8f3112b227244df858521f90a4e9a284310e0a1b3401484991afa075c0ec86cf0d8218ac31281cb038e073c04e8441087e20342a093d503763e847e78e65129a05b414987250a56181a149c0b3038e027426490090526097a732cf4d1bb739946ed8a4a9e9b2a045328a311f5a2902732c5450a923992406c7050d9a12646be81d701664d14367865b0d82071c04e880d123e401c7a686f9075e3f6412f84c90a4214cc7fb4f4d8396027430394991e9a3f3a48fc1c7013a0ea4380872507d2038c075831704be3f3a406c6cd0932075c05986cf0d82071c04e86ff101a401c1d78fd904be132429585171fed203636786c1038e02741d5880d00de0c5c7e79001047e145c7068f911fe240a48178fe501f60aac167866d228d20361d586ff0dee071c04e94a71f9e01b40718f5288631c148088e790d9a026c05c8495086220341da86fd069e247a808c1cf038e40442dc878909721252808c70500521b3424a500d98861a345a0500b81b63c0a48cc017123140260598491092613240764023813a008c7e9500780de1f3c802cfa1075d097e013825f058a03b27eccfd91f9d39965338bf917ee39945f250018d9a1b0426491ed09313ffe04e802d1c693fee08a90f29ff33c347de8e0d1fe23b2c808830306ca05cc07d91129fef3c347de8e0d1fe23d6c6ba9010901b203407182c51f9d3fa65c5858b16d93f9e3a0873f16d93f6607182ca9ef73dec1d8820103bd3f4e1d883b3013e3e827e8c09d013e0eca7e7cfa1006e3e960e58e349f430d3c9d84f8f813a026c0f14f8581324ef27a7c3b30762027c37c8f4e9e733ce47a14f7b83be078c083823c9edb1d0439f8c1e9ec323849964f1d9e3a126a7acc30905953d3e3bd83d121920ecc18a876c9e8b0d241ef871f1c820e427a1c77b07a21dba79ec7051b45181e382834f0c0e1c02792c5fd0d264e7c9f84f2385663f9a790c235081d3c3e13283549c3304ec70c4f0786924e72781c0e7041e432277ec5810e7e239c43f88cf116e162c6d49463037a1b9436d86750eb238261598e089df309848b34571837a15c277ac73d0e82308216ec8c9119e431c40c835905ba028ca1d4ee78276084c0ef4ee586920f7c1d84edb86920f7c1d74ed984ca3d92752c7411d492ed6385870d17691c563ba87149da31c243868bba9d7f0b2c9ca4ebda31a3aee83288d70dce3cf275bc6dd1fbd3a8e751872e9d57238482a4ea1967e1a3c61c4e8f84d609a454b4e8d96423da45d14e8784d6285a73acc170b02309a733c26b1c8709a454d4e418f9e0eba71ac3b507620c4c1654e338f0a35aa54ac26b152938261dc83b29ae348bc5654d6d8dfa0eba620d0630e5130fe9178a8e830b085c0c24c3d84ca2b522e3cfa51b1d16fe1a483db075d16f61de85bf0b8e16f41f88901118d16fe1de90551e2223542df9059118d30ae8778be1837a4d7a593c32520d92c768638f64901b20341654ad78de64d42567c68d11752aee18f879d8f3a1caa548c691063e1b52545c4331b3d29f685c935294eb1cfc8cd49ed86920eda4b9c68b27c651aa486c31f1efd229e8e093528fbf1a3c45d459188721fa223dc4391b6a512c453414d84d609a45484029a68e053448687df08f600a424580350846164435982cb0eee1d346b886f31cea4f7c27290f2921b1ddc9a3802901421d347438e671cea1bb41f08ed91e451f7e3bb83d10ee235c426086b31fd2122a2c8c77724cd11ee3bb8f4e877f425ca35426f8bee1cfc0e08af8830f0a6c32c414da6aa05349b5814d268e061c137427f827e1432137c4e11219061e9a3826f029a1e0c270827f08f613ac2c184e10f0611cc4b98b89143617bc6b585e9042608cc5ef8541151204fc286887310fa21fc42387df105e15ac1fa83f1030a061c1ab85930b220efc1de812322e925ce270878308e61c242c185e90a8202f4773447b8f0609fc5b68c15183e1c242f785e90466150453a813f0e52235c4138ef506b509fe6108b8b1886160c2f78233151505361379347029a11ec382874d214e11ec218848b0cb6127c0758a1908e61e1453e8abb09d625cc13f8c2f1f1e30f474e858b0e1e220c443887711fe363486c8bb907720d2476883af0a160b2c219880d8c0e38ca13fc65b08e62b3c5948c2b17a627b4384918d15ae3b3c46b88dd11c2099419291b11dce20544409197108e0fd41f782b104fe028c98b80f9101a0b62567c4731d352aee58f8b6d159e307c3848c0d0a8a2f2c39488e1108e235c413881504ca0c94593835507de028c1a083b9273a0b6253eca19014211cc6108b8b188630c461f8be10a8a1c2c6fc87290276235c4708881108e4c5c0de81df1f8a432223dca1908e629f455d8b1d167a30dc617868f08f52c7674d8c2516521a3c7bd8bf495771cf450c8b1f182a307c606868f1e8529f661c879b943230845c58b3f188630c43a0868f04d615143cd447b9d363afa0a6d34704de28646b68abb268e09bc50c80290142382423d874d06721bcc1da81c72246))) (q (ReplayFast.packedGroup 6 0x40d42a2858515d22bc44a9895115ca2b8c27585f70e1a415446b88df11c2228443a8801112e211c6da865d0a1a0d141a3843708761e3c3c9886b0f9a050c10b83f30b9e17542c48b4d8206134a4efc1850a8a161434789df0fb61a3c2a2858517f21c747f388e9110e390c5a68ee5037a3a9c2c387770edd2d3634785450b0a22ec46b90f1106a2d32721c68f1fce22ec46b90f1106a2daa4efc68f030a15142c28bf907be16443ed85450e821a3c2c28ea508723eb22c8c68f0b221f6e1358dfc8b233f9c9ee8b46830b16145fc93551eda06145798b3d16421a2c46490c710ee36ec5208fed1c862bfa0c2c59126aa2fe47b685850e3a1a3c0c288e9110e1ddc6d1876f0de6161c87583b0830b1a3c9aa8bf91eda16145b789df179a3a3445d8fed1e8a1f6c53b814b027e151c0c249df97f2278c4ef871d1e9e1dec7ca4591a6aa2fe47b6858507be16445798b3d15fe1a2c46490c71c87390c7b2459187be4d545fc8f6d0b0a1a3c74688c9218e164487ecb891ed22ee22c8c68f0b0a13ac7eb859116c53a363478b6f10523a3287bc8490f6143b63bb876ca1d706f47534c9d914a327286dc5b50ed5434e38e8f430b6a0f443bd876d1e9e071c04e8ecd215d433e3bb948ea0c7418c39750c9910222cc2b6904b217b161c3488772a177040c17d90669f2b3d0c0e3876d0b6a42ba509c70d1425171e7ca85030a0a171a85ccd8f0a0e0d6a85bc72920c7418ca1a50af8d66431479080ec95ab0d0c46490c71e1e2b52720c3491c82359a7d2c0311f49426e05c81e4a12f02848f75095a46e42360e78481208e3e82843c23d204d3abe1a18eaea0bb22ec47c8711118e1e8c1dc905c953b09ac54e4a9584d22a5258ec26b163941e60de81de953b2a7457a506b864a0b6a82ec3410761416e2c58581075e0ed41dc81bd0eb21b6c4624f238b1622ec79188f927353c8e2c585811176239c47c887f11621d6c616867107723c8a16ec26b05b9415e6c690951ec9412e2fb8670a093502471a43bf8e7e0efa823c1470172078a3bac7030eea1d32822c267144541062a1903f8872197281ecf65287e50d281ac7410e7e2c7a7efcfdf286940ce3a0873f182940c6141863ca05f404c753502d84ca2b6a815cf6504ca2b0a814c13f04d618822c8c5430b21409e0ef81e1204b01540a44b0b8e7e2c2a811c54b16b9408610b8a38a03f13d4380501d88e640662198494a02b21fc2b65013910621dc32e501180b2078a773c50d1dce4efa149c661052540361da93790761402619294e69e9f0f447a7500787d24322800c73d0e7e310a7bfc729288a238409d88471efe077a7fbcfcf1d4d2d369ee8b4c9b7704fc6dd4fed82ca3d12570cb3d06920ec41dc90d90dba0d541328ae09fcb15347f74fdd8726269a7ecc5870edd2eb69ee8def17593f3e2c38faf8e3a3d0a7d6d3dd16893d862c3871a9ea743dc32e41bf837e1f9c3c94f4da1721ca279fd0691d4d3bd609f8a6e9d4f13ac4624e6582ca46da606c7410e7e3032508c6db1421386e39f8ef49bfb3d8441783550dc61b749904c2d89d650725fcc5b1268d0a4e79e82928d9f1b3c4af4bc78a8a15242a68a6690e702e470d46cf8a8e152c5fb4607869e0eba289cbab0a862e62287c3430e1a0da2149c29309931c149a8443188ae3b52149c431087e11041498513077210cc38286250d9a196c36784c9073a1c9430384e90a1e21cc7b6887d178e2fce595854316292f1e5e38e050a861a345638b2717892f1e6198c2f21fa30b243ec5850b06303a439cecf0a8a15245f98be5161e2fe42c190fc8a1f143c09d81df042621cc3978f6d1e9a16142858a1110fa21d4806884711260fc42e7858b179921ce46b88e110ea211c28585850b060fc45e3450f90e63fcc287887b11be3ebc5c68b8515e643f45c448738a1e21cc43e887b20b220bc46f872f1eda0d6c7a683570b0a1b74508900d21b2162c75346cfa68e13cc91b85b30afe12440f181e121021b3c37c872526f20ed2367c70129ee3e82289c3b10766008c1a78fd889934d14367865b0e0a1b34149843108660ee426486f90e0e1c941da831307d2186c074820f040241d429e81df0a8204ec6fe8ff30a2621cc43d905911be3ebc5c68b851e7e2e226fecdfd0dd2399427594451d4f2b441328b2089934d14367865b0d821c1436684310c4a0a4c220843f08661324303c7050e02181c1a883a72136122c24c809b1f42038407192ae89931bfc27b83b51dd61f3c189907d09923a9c87a83e90c3608040dc4ea782923dea264c6ff1c6a009c1da87cf09d20ee42a085150a32145c014838d099251a40ef813b1bfa143c439887b20b2237c7d78b8d170a2d445c487111e7d37f67a98f6d1e9a16142878ea7285a37f4508887305ae403482c887f1fba2cf433387569ea71cbc46b88750a1d2e1e3858b869e9b303c6178b2b0b061a347524ef1864a0fba732c6e906b220bc47087291bb616146fe4ddb89d6303a4a6c94d16c6150c5bc494d9bc23fb248fc549172920362c28583178d0a4e0e381cf013a4d142188441087e1c14312862b0d9a1b0436782930f1216e424c80e503b2075c6be8fa1101a0e741d2872502ca1c0428a81b2901b02740e381cf0b7203947d084c3093e0364406891f0e02401c28e85311fee06ec4a6480d8a521454835880d129b) (q (ReplayFast.packedGroup 6 0x2eac27f8a16868b0d7c9aa82dd16562de41358c2f068a4d544fb835886bf4d5416e8b2b16f209ac6178589068b21f479742dda6aa0eec0c282dd068a2bcc59e85f715ae4d5459e8b410b0a40041af8b2109d6162c21881bd185a220c442888710ee22dc47f8dbb1e4a290459c843715fe0f2c1c987231c8110de1a18711118110c67a883b115fe0ee41a187112832231a1afd35512ca0d660e783b5216238d43e78430868b0b7456b82dd0b0a4d541dd818520021d644a98345183e162c45d88e711f221fc61681bd1ea20ec45dc83b9118d0d169aa83bb12a640042fb8345272a0acc3e7835f1ea206f49ca82b3079616145b7858b185a221445b86710d223dc4391935107221bbc76a852f0a4637846aa43458bee4d541dd89530b0a40041a2826b0e92239c467882f10fe22941af82b320b62e8c1a187111dfe0d621afc26b0b0a233c4528d8f087610dc21c88e7116221fc3a4882f103617dc6fa86711ade0b6c34b80f5014e1ec43dd87e1109221c423a84d30b1630b42e8925306b50d162fb858526aa0eec8008b5116de1c44275858b13be06f461683451106221444383b9118222dc47f83af06be0d8479287550f9e2e1434893510dde32a467f852f1da9277e2c583b10772231c47c88751bc240fc5b149538b0a40045c68c2304d61d24464881b105e21dc6dd8a8d04623d945de939507960e4c15984090f470c7c16d4759839e0ed43e78e3521623ffc218c1cf076a09741d883cf2182097c23e857f0de24d4216ec58526aa0eec0c2900112a60b745a08af3167a25945848b210b1622ec47388c91e4623e443f88770d221a4c6c68c2d1b762ce43908aff037a29041a483b1076a42c471a90471f4a0f743e7825d1dd6196422b825e85bb254c9aa81850b0a0eec8008749105e10c41a083490eb243f42c28e8d11ce21fc61681bd09d617dc3d18efd1e461c4433682dd16a11d665c68f69177910c69aa83bb030a40042c288e710fe1d2441788bb11f2254c2188c431712307c7b4858b185a2ee40de8ae088634d541dd818512a6277c800858511ce21fc21881bd185a3f5c5b74431a6aa06144a989df1f4a3ffc1dd9001076a42c471a87cf0bee161447388b1076a0acc3388691117623e41d883b904ba007c7928eeb13fe0f7412f84310b161d6438386dd05ba28047b844318862306a500c4570cb127fe1da82b3076216143a4881b201a3a3410084eb0b16078482e80a31ade2d424efc3bb2002161446788a5171a09ac6c78439180d254e2c48951839e061437f834906a24cfc2bf92370b66401c07180d7211a421a2c4c18508333ffc7d281cf07620ed471a801f04ba1f3c8588eeb08320f7497d825e88333ffc0e7900d1e060fce014857c87771a3c3458b3c868b16142c58c2d2316231a10ac58b14ed06160c28293042a2c941a28b73184a1a3439f8bf91812160c275871d07762e9c1ef8ee51db63fb40de82b314f60fcc36c8e6e87770a4c612873f164a1a342c18ad4842b0d140c28293042a3d3c1e881bd039e40cc2a285890776106441a8b3116362bec5768b2f09d617f45094589a1a6085220ccf4f038e02741e8877b0d1a368c50086ed0eda1ac485743bb8b0a1c747a185871d8a1c3479f8b9c842b0d140c282930b0a151410a8b3115da37e409f8a3d17f22c6c275841907761cfc82a8a1311ae17f43348881165e3d842b5441996621cfc9ee83bb9fda2bea10ac345052606142a2858512a22fe4819895316fa27fc5018c151bf204fc54182151fda2eba10ac4eb0a8a16146fc813d02821c3482a834327ba284c46b88e1104e21d444088471eca197416b826308320fd41f78f7f0f1e086410a83bb037a45642c48ea692a740cc2a28d9c92a315142c28b5717ae1cfc34693dd11d22e3c43d8ee5039e2f246dd8fed14c10d160c293550526309c5998c370b0a1cfc34683451e9e06f40e78c1720d23fda1a2c29326aa2ccc5bf8c370d1a1cfc613858511d221ec5fc8c171b762a147f68b33186e16145fc8c1709d60d1439f868d17620d0ca29883518690d165ec868d0e7e0ee483681c1864a2b720c2c34517f20614606895116522bac58c868b0bee160c27588bb1192235c8638eb1027e28ec7f68af90e1a07024a8c68f030a0d145fc8c0d12a2254c5bb8a1904d63a1c6fe8ba90a9a3fb453f495392a6160c7f9826b0b8e1c2c41a8c0a92a71a3c45d88c911ae431c45187cd1ed620d45ba49518d1e2fe40c28c0d07be25445bb8a191d0e2ea24a8c3df17f206141a28c0d12a2160c7f98b9b04d61c342e3495187be1a3c45d88c911ae431c45187cd28722d223e6c68f04d63d747b18dfc868b2fe40c28c0d0e3a4d546078ddb10fa0d149aa8c2f16f22cac2fb868b1192431c7cd8ee51db606f415983f39616239c44388b10ada42f43384345830a4d54617868b17f221f460683df16f220a47cd418597f206144ef8345206a15142c2871d0f9a37e409f83f309d61e4c3458835147e2cdc7f685f514262bf21f9ca391fda0fca3e6d0350a8a16145748af109d61a2c3e68ae31dca3b6c0de82b32192235c878883515dd1f362fb868b0e1a415446b880106820ec41d781bd056643221a2d0350a8a16141dc83d107be0d141f984eb0f261a2c57e83431426185c76147938a8a16146f543f3a06a2c7c57b868b27b90d1e2758a12868b) (ReplayFast.packedGroup 6 0x285651d8419030a279456790010776160c7528a1508722d8a567c0a3179a2c845b7826b17da10e46c788a91036517c5684a83846626aa51dc1851ffe169c2d0871d0ef24b1c79b8a3b1e260b7251dc5551afe36cc2f68237135528e60c2878726a21bb485f80b90886198c01a8ebf030d285e0e3900a91cf40544734a1584d6233c45287dc8cd306143c181cf0cd2009c71a49e589c212644a8c029100312fc9874669839e3d541d883b52186167c2d193b68bf7160c61045f98efe156c50a45af9ffe06140e78e352186009c076847d0b3e4be22d0c3e3038e0ec22c8c4e105ba16ac07680b328e5138e1f086b30ed90d1e2d5877085bb1de499e876a8527138c26d80ec84df06140dfc7790b423d520c2c50505ba06fc149826f13ca279c9aa8c27030a15342c18a7b1812073c279857f211a0d1a282c2dd037e0a4c13789e513ce4d5461381851852160c3848c09039e141437f83410afe2dcc846944714f514160df826f05260b742c18c09030a0d1e3ac841885bb06fc149826f184a1cfc592868d26aa309c0c28e17185109be0df9355052609bc61b85450b0a0a4c9aa81bf04de30dc0c28c390e120b745d78349068e30542758504868f0d242d742dd85264d540df826f186e2cc45be902d1e5109be1378ad705b90d163c2840e85bb16140c2826f05ba06fc1498759068a0f2c7a887251c8206f41c98545068e1c2439488d7110230b439f8acf16350d1e5c08fef150d0d161378759030a0b740df8293068909be16e81bf052606141a3834912a21cfc2c2826f0d1a3ec457d8b35163615142758e9b0cd2284a1a3c585030a0b740df829308320d1c3468b351636151427587090a0b162c50043478e7e15146f68b81166a37f41328ade868b1cfc137868d15f62cd458d854509d6162c1a2426f8a8a09ba1a2c9f720a909be9ee8def176506fe9aa834506820d240df826f16ee30bc5948ba904d645f2137c591068e0b740c281bf068a0d24282826f1fea1c2451d426f8d162b8457c8b190e1a13ac13745058b220d1c1a283410bf22b842818505150517e61a286ff039e15fc2398185267e161c16e81bf165a285c8c6459185ba06fc1a2834915d62d243868a38868f0b740c281bf068a0d242fc85910bee1cfc1a3826b0bf63ca430cc58317350d1e57c8347163117ee345873f175917e616e868b0e7e06fc1a28349169216447f993dc8b230d14379935112a110ee5d08f97163d06fe16e8545068a2b5c0df435984d63ca46f78bba837f06fc1a2834905ba0d640c28ed106820a4c4a887291c36161446b9321104e21d41af83550b22186432e41bf868a0d2416e8359030a3b441a0897b12ee2e2c5788ddf0d1e161456a8b6d1fd213ac6f488d711aa21d44408801269241642868c2d0bf217ec21d90ef023e07cc0df4ad5868a0d6416e8185171625e44be86ff039e4cfc2bf8587211a16141a8902726a62a5e109918e950709ac7a58d8e94ff1e148628410942f235c46a88b320b237fc70490ee86b30d142c2818505ba0d242a2868b0e7e37b439f835892cf4f744b3460d87a23e547a7460b9d6e18722c4c7210e02182c3064345942e0d142c48b2904d61a3c16e818518621c2475e45898b122a0c2fb868b05ba061450b834514fe1c249178ad50b062a5c570c68b0e7e09ac46490c7114642e256ac68b0bee35c2541c58905ba285c1a28a830e121a2c39f93211477160c51d4a838b12061450b8345165a3fd47eb45898eb20d1450b818505ba162453f868b0bee1c24747906494ff1a2c39f8b2d1fea232486388a30f9928ee58c8a1984d6171a50bc34516ee0d145758a1714321c2451cc953154d28661a2818516f5285e1a2935516f10d1616e854506891e4e1aa81bd0dd215b21a2c79305ba0d142c587090b0227fc3944a0590e21fd2500c9f70e5127fe27589f791ae23544409059185615b24efc68b04ce42da4a9c5f70d162d4a47ac70911e9230664e861c8f270b742a282dd0f260d143ac88c10b0a2c7c3478dee91830b741a2868b12a51e4e46082dd068a16bc3c985450d1e254e2c28dee8b5f3e940e79347076238d42d985af07b6007c0138eeb27bd230616e83450e9e19ac2c847e18e121a3c3cdc26b1d7916462c88793963e1a2c2c28c948b2316142a285908cd7073c9a385b32019174634590b689ff1f3c1c84431964613ac57a8a1316010d7e3458ea0868b0b740c29355068a386c3cd868b0f250d6634588cf114a1d2441788bb11ae379c9ee87cd16010d1616e8185052616142a28345167e3a843ed8b8a868b0b742a28585039e0ed4159873f0d1623246fa887708e615fc97c84e90b0e3b9a16ec3450de64d44149935505ba30dc599868d030a40046138585068a22ec47c8349176230ec5ec89511b1a162c60b434585264d5416e8c3716661a346138585030a30ec800834517b20d6460b84eb16fe239c4648efd1e4621fc3358c2d086e06f47a88bb086b30b749aa8293030a400461d8c27068a2f645048358868b30dc599868d0b0a282458588bb11ce221c47c88b11e4a30d41a28c170b163c8c82d8c2d1b1a1a443e781bd17620ec48588e350e460f7400f803504ba196422b923104be02cc78e43459f4a28140e783b1076a38d400f9347201616bc77593b685bb4d540c2900107760b746198c2f16562de41a2826b0692)))) (q (q (ReplayFast.packedGroup 6 0x519424c88730d061d8405084851f420b245f180370396078c0f08127025a420429b44ff933613fc8d78b1e977702845dd4be38b721e245eec20f0761174e0c28b450ba64d9c3618498960b16142ea45d38cb6121424180a109921cbc470884711ae21d43018be3168a1c1492086cd0d061274439843317ba2c142e982c918492c162428483014211cc39788d710ea10cc5ee91c311c2211c1648b05184b00dc0e581e11f8a3f4a5eec0170cba26c2582c99b160a00dc0e581e103c642048dc8bdc8fd3034406e833e87130e2473283a4839b07343f44c1f89e64df260dd2390af92f360758bcc981b0c24187868297c71c1495d4bdd9f223a4c16a8ff097af039c88e4bcd81b20cfa5e3c0471b5d2f06102812f02d92ef65e386ce974715145d14bbb884600da5d1d18d11ae22042a4931717c92d1e19c82f0923f247c2a78b46968b2d1405e8ba2975b38347f882a91f792e8e3829369030a180c31691c524821a0a5cdc31705392e3618d86be970f130c22c4b8587220e720e2c1c503be07fc09c49c18e222702582cb051d362c0a5a9c88510320b620e4c1c90af50dae382836a96a3005c500893e968f2e542a28b98968b1c149b480bd030a12441b5d24126cd0846384836b26a505860e383dd044e05841084b3f807a020259ec11d03d64462500ca011b9e532c7bb4b3984ca0ab2594c545161d0d2e1a58b28966f0dcc3804b2f8a321c02596c0d701b21afa56bc7590d9d280656b8a0096530d3401b4b1f802e24fa585c31905392c062a6854514cd2bbe0338fda95af0aac1528dd694272cec5094ad582ca3e2429e84f508b12a5639290f4947302f424c4a1994322f142a18bd4943315242a28bc09427301c2a18c328ba72f8c5ee8bcf0ba643c2500cfa9299637ca3e0c0690f81277e02e8148930f20cc47d4967825604b4380495b81b203a411e4955845e3bb2473c6db0ad52006098853a8fdf02c40f047e989f615ea3edc72b231a2e1a364c60305861a0c9a286c928c11f366508df08cdf0ef446644db879a4a8a218ca790a962fba013c25d0a82061401382390f0e4d5a013c25d0a82061421883491ffe136c3c184e10be217a43cd81d7076a38d416280270fdd19a638489730a063b0226dc349030a073c33490c3076a38d41d884db004e3f22334c1cf076a38d433782c50b5d10c612e8541030a1e0c270874d0be217a4379822b0cd210c480681d70f37200424c4431830a1e0c3a686f30cd208ac11b86ed09c2138c2d590970862075c24c47598a92153451b46758a921534536466f830a402c11585ea8c1b13ac2c188e688630ec471a8431076917ee29d92bd0a6913fe00b895886bf0acc1af443b839e15fa218c027276d0d7e239867486b3035c06a83e884df137c27393de84bf17dc337425d89fe1c9c137825f0692097212fc26f0bf610c412f81850f0e13fc2708d6b0b0e2b5c768843b0b0613ac500835f17160d6459f4431830a1e1c21887588bf706143c384310bf5097e0c2826f0f0e097c218c6f30e99097e2fb868b0e7e09bc27f87270eb217ec12e825f08621c24306879b187e2b8a3cdc18509c2256c82a460d8e522c3446b85c7914236d212fc5fb0eb21a2c39f825f0b0637b43ac85fb04be13ac2c1868b1fae1fa421c8b6484bf1a2c39f825f0e1218345a3826b0b8e4c82306c70912cd097e5b88f97174909767d2818528661e1c11c93951ea20f2c3e781c7081e103419a833d07260b2c139801f04ba097c0a484df03ca35ac25f84c7098628e424a45fb830a50cc3c3823907a217ec1d7840f0dda0cd43068027059517ee0c294330f0e08e42d083d1075e103c19a92a1059635ac01390d084df09bc3798419a6d20612137c26f09fe1f3420c8e1b030a1e0c27085fb0e121e6c5788b1f1cde160c2758729147e27dc11986168f371c2434787db0b061e6c5b647db8d1e37b22fdc35f0bf62b523e6c26f09fe1f340c284190fb61a2c27089550e121ca44adc4eb0b06235c4fb88750b0e1974014901892ab160c7528439162d1f6e3458b2315d21c246f78a950b8d1f3627f826f0d161cfc3ed85831d4a233c3a48439114a20bc3e68ded16c91f6e27f826f08321a2c39f87db0e12277c6f68a1915491f6e2fb868b16022dc230bc5870bdd164618683e884df13fc1378b0b0b2210ec3a0858309d61f6c5788afd1e52284c30b93dc8fb71a3c9ee87db169d10ee21d8b6c8b232c2c2d0826f1ffe061439f868b0bee256c2c184eb130e1644509895515dd16460c287830b21261e2c1868b0e7e4f744648ea5218e228c21c87cd1689256e0c2898712b62bba4c3cb29130e2bba594c70d12cf41544a988d7104e3da4552459192ce1642585cae1030916463a686ed09c61642580c26b11812bde1ef883495df169c38e82dc95c30f7c9634ad597161f6c59f4ad1877a0fba27fc18509fe2b3e37993689477169c38d4a158ef24b924f2c59d268d21de8d384d489ff4d541dd89e50eb213fc50a4621827e188227fc9e5147606142fb84e1030a1e1c3ac823920020eec7d28d6b0be2161c28e85570a3e409c27f81bd10ee2c845b78a7720522fb243bc58309d615b444188770cba10e46038b99086e2d8a27fd395079613fa4f2ca3b077610644f28a15983e160c75284391805279651d8419077606144f28acf0b06285475284391629) (q (ReplayFast.packedGroup 6 0x434603c813b0a820f4c0b281b2a1931d2c381839d081e058c825806d0bda169486250878c3e416e37383549fdf17c42f6852f041a01b438286ef0dda1d2c3818663263a1b44361865906f60c5c207839c984b1f4c3f88f5492bf1bb4378853a925336146be82ec87a704ec6be81e480f301e42a6818102fe421c09d85070e060f4c1d28d1d1992316411b824a87a708e448f9251189d01e603c87030a82416c283895f0e06294c3828a85146209a4494874b07a608ac86843d38e961c0c8648b011fde0e8486282390be217b420783d326392c063828d1d19ba1c6e02f8277006a110a03cc07909fb152452340798a9213f42838b0120b61bbc38d870900f21f844b98a6b0eb229b41618c2496031c142a48a688e3715048238b010e3629c2805c68f20151c6e96391f9142a36ac18d90710e350d4e11c85ec80f317d4385872b00f2235c1a988a10c3d446e235846d1a6d346618282f71a31445e17b828ca2270054146510981ee43f648b8eb6a1eb07dc49b50eb81fa36ea869c24f1df943462d485eca1931d2c2d284df0bd113fe37784fe877f1a2c1df50c18b6a4b5a776d071208e1bb43788eed01d942f6381894d0e0a2fcc13590bb9c16309a85cc7050e0642de7058bf0a14b014c918508d8e0a48c2843c7030a8e04fc5bc50718dda1bc410181ff0a7141a6529826b1509417637686f102c614e410181b2a0b704ec7c7504b8de6174a823c6ed0de251c281ac0a1093140ce4aa80ed02120792818c4570a7940b63918390a0531824341501f8e2640c279cc20303fa3ce280cc4732605405618b948a885f10bc2ba848aa027502c165500b84d6182a803c2690c153ffe35a8d649ae3131c6b84ff7890a4be27fac71d0b6e1dba7f8c4c7097e4c0a5eec20917b93fbe4fe83a4844317141104fed87da0be48a54fe98a32522a7f3c24d26190ca67c082ab065137c62c58df09b6b36d42a48c409fc318246124fdb85aa03d48524fd9825204b42bd4fd78d4a4c0a147c303051d35de2588d769f9303c40414fad83da04043e34aad8ef60f5c3b749019202517254dcadd155a09ac54d4fa584ca099c5bf4ae395c62d2c1328afa95c709a41338ae29f0300fc7c04f9b807e0202786d4f5030605dc7864f97855236ca224c069089222627cac25524510ca68ec83289f2319143804f81855601fa7bfc30311313dc601d80809cd7025c04a8e6a9edb129c16a90ba9ed305c47294f6384820a327b0c045014d213642687ba8eff1dfc2f84f5d841a41c27aac101251d3d3e12a831105353d2e02781489e8b4c542268f3f801e005413d4f3b88c24a6a79bc68d0d393c9625984a70b990db6032806706d93c8e18c82a09d7705940dc460b9d761b643054ebb9d761caa781c4a109a509e602f82788d533cec354868091fb22bc47e4eff86720d1277ec05f17753bb690c84b70a693bae16382bd03093b9e03191e89d9f19f40144ecb8ca241d275fc1f9126d3af604f831101d93ade254841b089505660fc81589d63360c98388ea9d5b180c3414ea5872652da750c6a70d053a761dc8fd89d3703ec0414e978c124cba746c5851e9139e638b8f311cf215147894e799cf21c5c7894e799cf23cc400b8e971d1a3a6a74bce971cf13a6e38e89c89d2f1bdc9b14e799cf2266c392871d0e0e1ca446a9059002e26146c689c89d27073c1d84e9188e61a02707c06f00da383a746c58b13613a262c28e878a8a3c5a73cc6ed26a1390e38e807100da13cc2d8853e9c0f375c31b8e068c7f22ac31f4e418772386e1a493289c1b02f45a34e09a65e0b0c6b64b0b8cae2c2a6e8c4a31ba137160f98dc4928b05c44a244e38eee138a700c0bd0935097e345825e9bfb1a2c8254df38d1651aa496c20f125937be079925e8e771c643bf83970e7527ee03389fa9bdb05d490e4de983e64b8a6f3c30722c537960338de49bc3019489f489580ca22526edc6372806454c1474dcf8c6e45cc03b4dbb88d201040404db38ffe1eac03f8007051936be0bb8dd108c6427c0a98013000a4f6a4c9c095284108ee11d8993176b1de42d385ee93271b0c8fc473b8ab61cea4b6c5ad0bdd1c6e08a91808477169c38e82130ef226544c9876b12da4b5c38d831b0772080411d80ed172204542f48541176a15545dc4bb5976a4cda11dc23b07ad367699a872a9b1f1ac499c4d7f8b564b5a6b8c30f27d50f5e1ec83d701d935ae11d840e994316747674c9d9d9638340b98f0c992b162c4634c3f8136028424d4c35813a02842bf4b4582d20e32011c09d013e036c06e92af0045247e11c81e48a27247c289436b86d62d1461a4c3983ca078409493ce986b1c147004c0d806e072c7e94ba386922a5256ac725203d27de2c589f6936f404c74e436b8cb60daa367c0170a8a26da29bc6ab181a1b5227fc6ab0d050dae38293690a6e2d140c286cf06d6121427f8a128d9f1c1473c44ff830a180c382874d0a6e15042648b45088210fc1b580a11d5211fc27f8f130d9e3e845f18e9115aa057c0b18bbb05921a0c8fd83ae89ff28648c688e1108e2e8c0f0821307e213fc1dc8fd2974711cc0de8ba298673ab46dc94f31af130c6270849c8a6f4dac29b4c2b88b216e429f4c258d4a1a0a439c7211d2d174e04e809f076914de0c285d30a6d1b067f08e891f0114de3018f13168a1c149a286cd0d82) (ReplayFast.packedGroup 6 0x5540a283a482ab057c0aa818701f203c466481db18f5061e012802b030e448c0af812902aa1c146af8cdd007e1bcc19d8339059a17640f082e307691766019801d028a127c38281db047a31ec2dd84df014a348c3dd887109ae11a42218d1c830f05543828d5f19ba00fc0af8127195a009401580310dda1bcc19982cd01d2061c0bb8cc91b5a076c1c58d1b18f60a6c07880a519e21ed415383650ffa248a0c3c0e902be049c0948cbd0e0a357c66e8155004a00ac0188333030e36b40e2c0bd03c1061e65686ed0de60e2c68d829b19e20a9c1208dc282bf009401586f30de20cec199815f038a03b20afc6f30de2176409c8d0102aa0ce4381815f074a1c146af8cdd20ba1b4469180fd023600cc00e80310666061a2ecc12f03be07fc012802b2246127c19c870302be0e9465e815520ba34943688d2301fa018c08d86ed06760ccc2ec823c9a03055419c870302be0e94901905d1a4a1b4469180fd00c6046c012802b0dda0cec199817302fa32b4664812f244e07fc65e849f12b617662ed82dd03c60b8c68192af1ba6346a0afc15f0de61bc40e2415f82be1c146af815520e20ccc012802b2246483c908816f006600742ec8ce5093e1c142218ce108d24f146dd45d98de61bc409c811b0e0a05548388333004a00ac891920f242205bc82e8033003a00c490e81878886127c3828703063e1b143318e0b030e1e947cd91db1b76118c67a86511a69061e38187050cc618bc24f913910ba34cc68084570c5e1bbc376818706ba054406481f903ee1a8447a922d08c61762916c7050e062ff4563826916c534063178d3d1a024bfc3288d469a6744b489c82a725e252847cf8d3307563422705c62f197232bc7058dbb0ca21e94654912d054e528290ec15520e20ccc012802b2246483c908816f00660074659921d0f4a127c03187050e06110c69b86c50cc6354c31792ff1a8212f426186511a92354467d81f9060a4ff290ec1550066007438287031f36476c67d84430cc6194469b845f1a81484607e80f9199e06b4691520f804a00ac37686f111ca486c0af853ea0e305bc82e815500e61c146af811b0672339c01f8de306ba05740db8cb520e2054484f87ab241e020407e86d11a9d483e0aa8033003a1c1422186d11a7211a46a7507186ba032405f81f71f3a34c41ba8cfc9bc71c0c6f1505d82aa01cc012802b0dda1bc419c854100f2480c82e815f20e2448a901c703074a324a8f7c0fd258147b603c8c9282ab007419d907d02a90ae603c8c8e82ab05540adc6d118c9055600e80330e0a110c15c815b06720cec62f86c518d6129c0aa419f835a067c793cc6700f231220aac01d23da11bc0ae8c4b06ba05bc08d87050e06198c3178f2718c210542268855213e0552793c15d004a00ac37686f30ca20e4422b8dac8573056c19c833b003a47b4237815d00661c1437686f30e06110c3318c5f08b6119c6308c670ca23c9a0adc339067600748f6846f02ba312c1ae87051abe31440b7811b00661c0c627815b0886198c36281eb02a2317c3178c6b0fae116c8868c610ca2314c18282410521056e19c833b0572056a237c703073a316215cc01d028a47b20adcc4f02021c146af8c5106720cec00e91ed066611bc3628c6b094e056c43484d282b731ac6248033004a00ac37786f30de20b348b087b31bde311c171868318aa0c0412182b90cda318c25f909301da15dc0ad813888df313c080801d23da05bc6348da50b8a21b43f9846ea3db44ac8e051e9a34e134a8e1d411281a0bba8e0c703074a31628dbc5e50ab946c69838156a35706ac0f2508d80b242328d2c70500be468e24c91998846110a8c8c3012771463e88c88952303004c225517d876a081c1d74af996922be41358ba6a2eb1bf433d83b4a2e716e460d80eca2cf04448eb4aa19542053455e5165821e458e0d7808e84f3110c01a8278920324046c64c1b81be036c050809d1835457604d809d033e0782011c02f0036008a8adc7b522a7455475b5151813e0274952514b8142027c34351478c5e114a8a1c8591f5944fe9088db6988331046f951358e8e401a770d24d0ef23b82893c74b0aae17c2892c6510cc5447618d8682a1a346d46c050c988c6338a85cc47f0d0141c629c84c30a75382e85c8cb1195e03f497f4b8587f2362a1e9c0fd01f6344a03ccb0107a601e42a0813b0dda1bc482390710a7614e42618e0b170a1c0c382874b0cc6194432486d50a820454381904b1dda1bcc118839d07b639925c2c1131f1e1bb437987031b5a10049028b84a17332cc3688caa9fdf33943688cda9c17150409d81b7021a41f402985071a392c0603c83d303263fbc38287030a0e382c85c8549129a309c5808ad8a1731c0c4a68ac1160242e2705c1930e0a1c0c2a18545129a382c5638b0184d22c027f7c3d3046601e2747c70d22ca3d9261ecaa716e6099c57543d38a8201e409d83d3036606ec3a5904b1fde1c0c4a685070a8201e409d83d3036606ec0b7870321a20e741f581e5219230f49c8870504e631446618ce101f2124c02c8ce52462172c67182250fe6374261ec54103be079438181bb073a1d2c747840f187a1bcc17183ae9d1f0984381839d07ee30f41d582e8987b1c14592854521792c967478c3d164943268258703073a01b43a585f10bda432408585a509b5))) (q (ReplayFast.packedGroup 6 0x214442b915510b23944725910d0f5e23cc1ae807522b22a0c0b7819325fe02047248e57007207a40f781ed1c8e398472a809d025e14c429482530752109401b407581f201d47248d890236492a541cbc11c8e07a40f98e491caa044c5418dbc984b2c0404748bf860e129c22c852f0a4618bc7308e5f0ea607ec3508dc7111a22fa580c1971ca50ade16782b68c8f06bc8bd46418c8e19024afcef1272e3c3a3e1c77701da363c3e192d691d723ac7128463207523ae22d845f1c7911be29085170e010b9e293852d21f50b8e7ad8db902f63ba214bd055176507262d981c8833f03e48b5415f8a661c020adc7771fe9055607e92751e0502a619c815f009a02a48e08c4f033e057c62c80a981520134381833902aa0e940d48dc3191601e46684155809a33240aa8d991a4905568f680a9809a055419d927d1e960674664404d82be0cec19c80a906ba11bc64383390e0602a41ae839d19260b340268c7b02be11bc14b8cad02b62c046f142979bde06ce3da87d31289013619c80a906ba057c237833b009a41f2054c21302be0ce416680a912be30948e0846f189606cc0d88c4906ea4c244758c5d188e1f4417182e722c231546ca8c5083670ce40af8c25238205bc4af8c4b0da2319423781b3015201bc37686f306760ccc0d3838b052e19448e1829d18de00d424f8458852f1bb4379895f0672057c612846f036647040d3838b02de312c3688c65015201bc19d8c61094631bc8e18297189a016c9824c4d82be309462386d118ca04044af8c4b059a314417780450756029492b8c4c98df07ac080809b05c6076462a8c4d012e04848978de10fa60c043f88c6b043a4a742e28c68984b06cc0aa8e0b04260cec8ca907c92bf06cc0af833b0672257c043815a92bf41748e041b382aa0ce40d98c2518de3d2c4af4c6f8366309419d8c6f010e369e8f68d2498df084c0d98c25036a013c19d907c984b084c0af833923823bec0dc41b38152084c0af87050dda1c0c3788339074a0e741bd837502de309462581b318ba3f9c6288c6f2386194429d4c6f859a0b8c62a81d9048631bc6264c258da24acc05483390e060e741bd8da7191207ac64f83a502de326c61281569b4f4acc381833901520e741ba837b059a01e465a8eb11a6223ac17182e70fa2341c67391611b2b090c6d342b98e0a4892054c15f067202a46298d9519fa33c495982b89b2b370c67840a98152365477d505d8336316277dc33902be47040b2846e9b2b02a419d8339010e056c4af8197192602a419c833b010e056c4af81971251257e38183a5240624a603c8d2482b7084c0cc925103c902a60aa8339059a24a40ad80a912be370c65693091b2a382e0d28f4a9b871c0c0d783a49b2b480c0d78c9292bf36540d78c7a815302a44af415b815224a40af86ed0de60ce416691c108de312c6308c4702de0e340f580f3261231240d38c6702ae1f64438815b1a13128c79d40a99252057c37686f30e060ce41668d09074a0e740b783910152312c623809301e64c24624915d034e382c63286c518d60c146e14e0b80e21bc494f8f8881530ce438189291a120e9495981af0da202a26c2c02108b102a61668eb11c1602a403c8c888153019c16681eb00f231b43628d85194600e418280a89d63320c65a9309193d382e6408c9b261232ca684c15f0dda1bcc19d8339059a0e342378c7b195a4c246498c87809e41f2638cce700f23232494c92902be1bb43798339071a35f42374929990e0b8c3628c710da2057c3818339074a382c4948d089c1705bc6258c5518ca025c0808dc3894e384a494c04d1251342638286ef0dda1c0c680c6590cc5321e362815f1afa31aa638c2fd060a3422637d12f0fa245846d3415f817a057a0c3c55d1a49057e0af803f0672061c64380fd1a0202043d291391b8631ec6ca8703073a382c1ae8c6d1d6206b40cd8c7111d631ba758ce0b18da01e46414e0b8e060e741ae8d95031a46e46378d5318e1370e0c38d011c15354e0f581569a03321c07e818702be00fc3818339059a05bc1d28d95014a1ed48aa916f01060a9c67886c523861944694862f1a3e129c2284c878e060ce4643816f074a1b446914c87830e0b346434cc589662262643c8ef1b85061e0af826105de0554382870306720b3436886c50cc618bc0c38c811aa6321c67d806f0ca209547a78d4106ba117c2328d371a9e12645dd805d1936348c1d2837b035a32cc7588cce990f03c401f82a723aa52820c3c7030e0a198c362815f04c20bbc0aa8339059a03f4234846d08c6321c6808cc502de0e940c38d251a3e277c901852302e632b2662c7030e0a198c8ed8cc50ca23d3c6a18d1f06ba0e941bd81a7035a32c464c8eb1199933163818cf119fa0e941ce81a7033606b41ae8c8f19524c246624d01859a4342643c62f1b2a321c63f816f0ca231d415391db221e52820c3c7031a01057e0af80bd0da2061a705c2cd11dd370e3688c809b2b1c0c1d28c7a9a030e9468e415f817a0ce41668c731a02057a699c7031df5340605e8c7301e2024c17780630e0a1c0c19d831f059a198c36886c51fde33ac23184a719c63654328849919ae360425e83050f6248240f38898997b105c65e45d98bb2134a65ecf030cda1766434885f08ed061e8d2849c82bf23bc381816f1df50556381833902be) (q (ReplayFast.packedGroup 6 0x7f4723809503ce039c06787c7107620fc350862f054250441ae8dc51c9d4a6e1ae8f4f1c9e0c0404b80e705360934725801f0542035483e8d5b220212c494d4f9b9ab603e472a81e701ce018c960835d1ad23d3c1508e4b1c9e194432582ab1cb2398c72884b1240645bc7cd846324494b066ad80f91caa039c63692ad1c960aac72886c51cc60c1c9598e590ca20a74a088e4f05ce025c73084b31c254ace0f38307096222547098097001e393c22992af8c5e5042956cd5b01f2039c1269495280a3964317864b1cc612c497f93ad1cad4aa67c08e4aa54b3d3c04b8e4ea5471b2c728529f81fa3b9a94dc6511cb149361808e6305ea3944325924c9fcf3f9c727529385f20c1c7288e63022e12ec902528f9e9e393a93dcd0910e21f62913c113244d4976250841708ed474617b87fe8aa70c5c08887b91c9207ac839907d1cae007c20a829d0c5e154c0ab50298d86397245fd29302ad1ffe3628e508ca7398c25381030c5e0bcc07588bf1c8a01940fb8e251c9a0c443298e4f280e223c34e86a10cda1d4c72d8e61276a146c3ff4e2583ee01941b28ca122b244f43fe801105213286005800d23a122fe22a88be91a3025c12383632952392c154914d1ab51ffe297859d1c8a15dc72381f12766157c72f865f177a05bc93d46979cc612c425984ad1cb2398472d851b1cbe3f84853859d0b62197c50986971942300c2a18c2e81c739140fc8e6103e2391c31782471cbe1ffc72a830d1ca20c6c731872101d6038c06e8c6d0a7611548148e251cb619b44688e4b04a600dc09a909c8fff0bcc06b81f706ca0a443ff909f02ae4fdc0b7912b1ab540a615986b920513d8e3178e5f05e6014c02f8d5b1c964f6407e846d1f361e94896925d1c9e0c4472682a71ec54976725862f05664974726830b1ca24a1e17582cf05562a4a93ed249044549d61f688990fda0dec0cf8e44a4df07ac0f692679c8a0e0c72a525f85ea0b3c195525d84860bf4153828ca4af045c72e84a3094a36e472c524d821e356c0898e49022e397407780d7249a393492b92550539496e88891cea4af03bc0878d5b022e39740898e49249a393406b925b1cb2495c14e525b822639240878d5b022e39740778daea4af00d406c8458a4ab31b425184a51cb20b9c730524d812e05dc0f582fd054e3e748808f5f06ba12942538e531caa398473183f71b1549260b78177247f05b472242b785ea0ada8b5c1f903ea07bc7228e471c9248fc8b58d5aa3cb12948f252439ca644c4725523d8a36397a91bc011051948be152922d8da23942912c6d11cb9487632893a108b14846035810f01d9483e23184651cba175c72f520d83da0be444c5203812e0bfc8ac51ff85ee0bf4728920d1c9d47b615391db9ca60dec72651d5884a4ea28e1c06f18da3e0403f8e4b007209340208037084a395a8d2c1f722a7394c1bd8e449e0742a40808069094202647818e511f2a454c435915903de07ac7308e451a123cee28f8e5e9e07040425082491e0607ac722819923493c0e080841b09423cec226915510d63c0a79dcf3b1cbe45947294f3b8202106c03484a101323cec434886710be226423b869523731b1473151a59cbe3cec8a9886a9f2b0bcc17a82f705f6393c7268f951cc542a622d8e5700a6118472f81af215145ae82e8e5102060aac01f80830f4a213c8b58e4d1d6246928b5d05d1ca2040c155803f01061eb441187a5109e45ac3179195234b398c2608eb71cb5465672882ab02060beca08832b23230b3c727516ba3ee396c26088111cc5458608693d31ab64174155803f2109457690f80d9006a194422c510f8352023a838c3ab1c9d1ee683887b8a1a308043af508581fa020a838c1a91ca541be08184d6a0bb118c230845b1ab6397c8418e568c8f191c726824d020622f48aa888f096201a4408862f282250147278317280e39540fb8e45053e40ee1bd8e529023118c1e0c4b108a10cb633682f5012e4e8c167881122c220fc40f87bf23220f041964fcd9f9a41f280acd691c9510be25f842e9fcf3d3c7e5c3751ca53d6e04b8fca9df7393c1d58e4693570a941548e4b1ab6191c9278e5c8c8f18dc25881031d62356c7298647210a397c7248d0908c226ac4354ee98c6e12c48aa87fd089a005403b41af835e394a758c103060a0aa42318d7691a30a9416788d09c7b123472b4e258aee429a705c6650d39373e17b806704f64624833823f048e223c1668e4f0d3a0eac33283a71c69370e7228db98a5e39826ccc003001a4b7a6cace4527b247fa6c4c21303c931be2518c6f10ba321e4338b4c98df0bec251869d0d4219943a78c6f089a45544358b4c98df079c6368413212615dc72381f303d207c472a8e491c8a0c5c93b838307d1313603a8e5295070aac72549aba2aa1142479c20b104205b428f801d1cbe11842328e5d20de356a410ce53032f065c0cd8d5b08ca397a03ac0751c92492c0c98131025e391c0fa81f31cc239541fc89ab06b2169c7bd407583d207bc0f68e471cc239545e0816f032e066c2978d5b1cbe3964232807522aa45bca5740758a5214c4636882100ea405472640758a5e0eac7278e591782065c6ad819b1cbe11940b780751cc6362c1f583f71ca20aa4197407580ea36c400492fc80eb12c431b8247012e0c14036806718da373c22682a9054e) (ReplayFast.packedGroup 6 0x391c9d98e55012a0c0c1b291e11bc20aa441d87d7a37239420d7c0fd020206ba24bc62f02ce39643ea80e908b23aa421084968cab41d472b416780f639340b38e450416395418181e7040a391c04a87d51cba07fc7248101041a398403386551ab6118c8f2465582ce39143eb81990ca923de22d92988faf1f5472e81671c8a07fc724820d1cc2171472f85eb222611840b18a668cab035404741678faa397432a8e49094604046d78d5b02ce397c06a91631ca519563ea8e5d094601ec32a8e4c82cf1f5472e84a300f639340b38e490cab1ee40fe82011ab6391c72a80fd11ed059e3ea8e5d020249ec0bc807b1c9a354c0b386548fab1f5c6ad87b91c9201ec72686d11ca20bdc07f87d71ab603548f6807b1c9a248c730912f1bca02540058e47040a081c7228e55198a0d943ea49239246083472249238412391c1078e5500f639341b291b30fab1f54491512f895e44bc72c49239caa01ec72687d71ab6493c725922f124537963eb8d5b00f6393403381e7019e427c8ae8de51c89457606a8c249bcb1f5c6ad87b91c9201ec7268cc52766081c6f28e54998b079c8b647d7998a3954100820b040e392472293b30fae3fa684f81528faf331472a820f1cc2081c1008e4901f21f5c72c912f1c8e025403d8e4d00ce079c7f480cea25f12cc2558dc59cc6371472d4fe980f6393417b922c8faf331472a82071c8e02541078e61041639143eb807b1c9a079c2578aef24593316662922c9b8b10a44294cc59b8a39140ff8e4901f208147238095041a398403d8e4d055201ec726830300ce079c3618da11cc6331440e4dc59b8a20ec7afc6c31cc5371603d8e4d1b8a0aa49164dc580f639340f38f5f160303ec91647d78402082c72481771c8919561b28e548aa703fc07d81af9c921ee46ad416783ce082c103921f1c89056617d832e81cf03ec7c0407b835e01ec6ad903b02b101ee0d780e718da01ec41d8dc51cc6394c1bd82a10caa3fa203dc167035e07fc72480f900c60834730820b1caa01ec0f380e700fe1eb48b788230aa60a6c7a7824d1c9e392c4cf92031ca212cc2528e630d9639722a9d03b035d059e0d780e701c2036c636803f0082392c72b824d053a0a6c391838102ce47520d7c07b1c8a06bc73185531ab62c0441d929b0fad154e06a91ed0aa5379e7e58e548aa705640d78e631c8a03540738de71cb2154c31793869bcf039c8ae8b0b8ca20a72580c1af1cc6391403d81e701ce356c41d87d701f22c2c72f93f7213e1eac042807f08ca00fc72c94951c9506be96f80d5003e379c89581af1601379e9128d5b1c8a05dc8ef47d79c92080472a82031cc207f472380e7244a0a7414d92df0c5e0d74731912f0fae223c6f352259c9208040fe825704aa0eda585cd5b00f603e40bb8b0b1cc64b7c12682551c96393c01f807f0f4a1eb489c8823244a4b7472a522583ce4b9290fd3b322d92c2e6ad8177259e2c2c01f92ad1c952c2e0bb807b253603e40f38b0b00fe002ca074b0b9076018c03d81e701f24a6c90991331c8e0c1c1038e54960305643dc8c6d036a0dc41be8b0108564872580c7b9036a05bc722815906ba39246a987d10fc614f40ac837504124ecc1048e47254e39520acc0e70536035490f407b81aa039c0ac8e45161601ec912829b003e2c04895522582b2454a585c1591c8a0354073816f1616356c895801f20760a6a7f3c2491ca12c2e0ac8e4501ce20ec7318e5325ae0dec6b4415981ce4acc1ae8fe71ab601ec41d817700fa398c72492d703fa080c126940527663984585862f1cb205642579224a5670354073829b003e0934959816f2256356c41d92d71cc54b968b6820727654ace073829b003e035483e807a9fcf3f9c31780d50c9619447318e590aa647b60b7808e8aa712c406a92f51cae0d743dc8e4923da39742a98e5525664b8e07f922ca3db12c420a810108b64acc2268e5510aa081c107909f276605647304fe781aa039c9c34f9b8962398a03dc1e701ce356c03d9405053a50441508e4b25ae393c1ae82ab23da398c04b83011ca2391472983750da23e6c72e8e4924aa03f40fe93b31bc101ee6ad806303ce18bc32586511cc63964258807b1c8a082c102820d03fe39547238e611c920c1c3a9809501f21f1203dc64b1cc6194472c84b11ab601ec073829b049a392c7298fe70cbe0e727f3cd5b1ca60aac728840107ee3e6c724407b9cb2398c31781e706ba055c3ec885908a2114c03d800f0026378418383011fce395296fc0e72451477e6ad81e7049a392c01f92d725be3954100820b040e392472293b301f2477a96fc25504ae0ee496f8e4903fa0eda96fc2551c9e356c12692d71c9600fc07c807f0f5a208c96ec99f0ffd4b5e72582ab0ffd48963ec885908a1444e72f8dc51ab61ee472481791c8a08140ee483b9076371672f93d9030607fc724483b9b8a20ec7244dc581ce31b40bb8e451ca63714726837b05420a6c327851921f5371696b81771c8a148c72c80f903ce018c1058e55060e0814723809522b21ff48aa8dc51b62114c03e91129b8b18dc912483ba5ae07fc0fe82011c8a391c72a883b1c9a371447b52d789664b3c730820d27b14b3e25884b31cb24b0628d8e60a44b148c72c483b82ee3924032883b1b8b03ec07e92251ca120ee1008e55060e080c73087530966)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x391c063811b09521a8c73086bf03d239243dc93d320ba1e2c6ad46bf812a45047a2835d11e51a8e03380950c4f07d406787e71b6d166e015802500f619ec07680ef1206395423c8e4d00ce04bc7238095026604c4063803318da1d3c3b287690e0239840fa8de71cb612ac2b380cf111a166a309c67b026604c40198c6d0c26427472c46138056009403d867b01da03bc4818e5508f23934033812f1c8e0254063811b0066184c7318637135612c472892111b5a045c6ad8e491cba07a472980cf231236fc1bb83f70fce223c72d835903861d3c2af86a30cca122a309c02b08f2393433d802500f603b44818e55026604c46368641176e393c30986bf0d8a1b0c33e8e511cba396c1548d5b0f723c0c7244613826204cc320803300621d943b387010596184c19d862705e12ede0978131176d379e33c8de696030ddc729467b8cf606bc72e8e0b1602356a705c1af1cba1ee49718e488cf7127c4818e55018e19ec729807586ee01d233dc49f08f23934033812f1c8e025406380cf23121f9c447867b1cc63a6425e84bf1cb218dc70580289d3304bc7238095018e127c23c8e4d00ce033c3f3867b1cc645648aa80d91206395408d801d1cb636dc73084c30972396472e8637083647dc2268d5b11e60574895467b8236131c260867b1cc1379e2bd848a928714bc72c4903825e0ee409883b08fef04c409784b3096239848568e5888f340ec23c47eb98da1c847c8447980620a6a063c0c705e600c423c829a8cf736dc72d4479818e11e473183071bcd13de23190a91ab511e606382f3006248a2063c2f3004a00ac018807b1c9a0bdc17e8e511c9e031c23c9123059511e672682fd1c9e0c0c72a83ab006600ac012801d1f420c14731803118da19ec23c8e6109ee3a64298813888f3393417e8e4f060a398c33e8e5b060639541d58e4705ee394401580c7004a36b472487f71cba0334064811b0b8a159c6db8ec90fd5031e72683051cc6130472d84c51cb2106c2638e61004a1fdc72e82fd1c9e0bdc72883031caa033406380c3023600cc00e802b1f420eac72385671b6e1f943f5886508f2240c3328e571286392c120878f007e4bdc6ad47f7860a398c03d84bb23fd1d9e3b2867b0e011c563b586f50d01186e2c38c6d0ece45fc723811b026213dc29185251cb21c04231861b1cb644fc75b461ba2fe00cc1bb876705e61fdc72883f70c363f9c38a83a29fcf130433c93fe8fef0bec17a8e630fee393a3cac0c903f601d41bb8e548b2721c48374259a3c641ba00fcc6d05ce398412b825908de397c12a8035003e11647318e4f0602025c0d780d9097a396c344866d0b2641f46ad45938b82129c031846d17ea47e49778c0517d6135c2c987949ed307bc8f24839894e12c42568e5d1cb2396c05088e4878f1d3c72481eb06ba03bc0688e51063201ec03981770232394c1ba8e5525260fb41e388390c9645bca0292a89d3705dc0f58005237937960fb916f00ca06bc9018e4f0f4a002c44c83031c9a192ca084c2583ee05dc491925b139b06bc636808108c611b472c8e5f06de11ba491c1f700ca06bc0018009000a00fc0a88e4b0fb21f4ca0688590c5e236c72c86571cc62256253830722b120ee72a81f71c8a01d41b983ae8fff0aa474d47d58faa393436889ab1ca11f56020841509621174317844d10b21ebc8aa80690a821b4472880fb05560bec0408e4b27b244c41bd8e551e9e01d49018e4e8b6703e40c1808089b306548b4449788b6455a103d4111c99059e44a844a80f7079c03d8e4d0faa39740b38e59035e081c730820d041e08247228e551c8e4ecc1818365012a125c6f084a70942398c72d84291d521a942d99092892f081c730820d1c8a13646ad87b91c92059c72c81792479081e26c8d5b0faa39740d781671cb201ec72681e701d20354252820702de49b48958e4b0042116431789cd06c63f9a103c4d91ab603541038c251c89081e3ea8e5d094a13646ad87b91c9206bc0b38e5900f6393424b82071caa0c0c1b28de50c5e3aa472d80991c25125e26c8d5b092e1f5472e807b1c9a03543ff82f71ca2394c8b28e5f25ea119c72b47ff9c8e1f5472e84a5035e264a26cc4970faa39740d781671cb201ec72680e908da11a472f8e5720ea146c31786490a4639847318e45225e20ec1828e25132639541038e46892f1f5472e8497094a39840b38e59247a01ec72687d51cba125c2528e61041e39541068e450406392410493b3035e172c0bc92f10fb221c426c44978faa39740f38497124639243ff8d5b222639541058207041e39149d98e611ed245b43ec88711b493da64e687d51cba06bc03d8e4d03ce03540b781791ed2397c93691651c960d8c72851138faa39740d78497139a248c724807b1c9a019c0f383031bca391410691e51cc1379603d8e4d0faa39740d78d53860638924e6c7d51cba06bc03d8e4d012a030c7238205040e39147128e548fff248c72487d51cba06bc03d8e4d0ffe0254001800b1c8e08141038e451caa05dc4e692f08fff01ec7268d531cc647446a98e630faa39740d7849700f639340f391e105521ffa6a9c7d51cba06bc24b81671cb201ec726806703ce20ec182915923c245bc1538dbb0102392c72b8039198b18ac91849238faa39740d7849700f639340f387b903fe07f41008d5b1c8a) (q (ReplayFast.packedGroup 6 0x154c3dc8d5b13da00e40048041007e236c72b8e4b10ae18ac126882323ba09d2408c7b91ab61e944278810835f007c72c89ab063e1ee46ad807b280a392c01f82ab13da1eb44119195053a06bca37401f8ca2007c328807b098a51ba3cac79503f239124d5c9ab1ca12cde20f8e4893db118c84249ab98da4aea4cfd2491c91250e25684691979240e0b7816c91e741f49d08d8491cb0bec8ac47b98f72362472444f78946116c93542e783de39220d7c31f1cc6130472d84c71cc213dc20d809900d206bc24f824d04aa392c72782f5225245ac14fc1f903f6499a00fc01f161504ce03d84c302660c2c40f946e8267146c2618c6d1ca214bc1738e4527b204cc3d29139053e0a741ae831702ae07dc72a43b79ca6239472882ff012e223407c835d06f60edc7228e5d1c26045c185807b093e20e490283c71cc5239617f82b3012e223493780f900de018c03b831f11ca0aac7298e4b06f649d41268e45093e23cc4cf80811206395c02f8942933f127c03780770072010472b894397763b2c72d84a91cb123ce1f688f29207117c235912f1cb24b0472f48f38f561fcc0cf48e5911a49bc1ae8e510aa601dc7e58e5507da2394729837b06fa0dc472291c31d36503a472c09d13d922360bb9152903f35840898e49022e397420fce53076f0d741bd837506e239146128e548547035ca028e4b0f5a208c3d2880b00ee207c72a83b71c8a0dec46182a303da39221dbc7a51016207c72a80d7280a392c3d68823227207dc20f82a381de035c1db82a320a2495472793d3133e392240fc0d7280a392c1ba82a320a208fc15b8e4e8fef00fc07785b30106392415581131ca11fae2a0807702de4f648bf8e528ecf0aa417b855300ee01ec8b787fd010a031c0b793d906ba05b23b2c55309ad055672b804108da0aa40aa86bf9d52396a351ce4503ee3652103c4b11cbe0bec2a98465040e393c04b867b1c9a26ac6bb467b9cbe119489889f91caa0dec72293d903ee463a103c2fb0aa6081ca0889ab1c991956232846b1cb241dc72b45e38c0618b2103c4651aee081a292c19b02da14642928b3688f3108442943b780c641442f18e4f1c96025c17f803f22650aee1858478805b202c348807b062e0edc727866d0576396432894951c964e8c728829d005a007c4728e5c876f12b4a08884f0c5e19441db8e58857712b420d884f228e19b418b880b053a08fc15d432983de4ff2060ce491ab60ca406092a286530f1c03d8329061e486a1e3c077005a006c01780a11cb612a472c8649293103060bb80c1019601dc03d806f00e2393472c88e31aea0aa4254801706ba395472d80851b161da43d583eb0cf61fcc9d98e4724fa16ec35f43299c92356c7288655093e01ec07686a31c9a1d9419483c7263a0d747248d5b0caa032c24f807b0b721d9c2af93b31c8e47348e743299caa0fb46ad865502ee03040668d691c96192c194905123211d9e63687ea8ecb39246ad86a31c9a195463687690eca1d9c3f5c7891cb612a472c865705ce0a723b3d3b30d7e391a3b2c07b26391a8e4718d751ca60d7472a8d8b07f61a8a35fc0cb1316157c8e681528d4731b43a6467b923e1e2232ac319063639346ba8e5480ef01dc0e58e468c4f18dc4d58613a62a3cfc22940778056009403b81bd006600747d08e8288f33f2c14d43b78836114a1c2ce55276e393a0afc1af09a504ce2a98dbb1d96395a063c2a90ffe001c145408b898612f473085671cb501de0af80771cc60c54097831b011501de0af80771ca204bc1868309011704c41db407780ee39347298131026600c41bd87eb053d01de0af80d7003a01dc15489ab1ab6022c72c40778aa60e1473084b308f2019c0978e47012a031c8ac9155231244343098e590c6e531403b461382be03ac0998131006631b484e459ba3c23b9c31780410ca90e163fb80670aa611e40af812f1c8e02540639189104644342cd8e55070a356c3dc8da11c910e1623c8067025e391c04a80c722b214bc72c83851dd1166e1898e4f048e01dc4a1447982be03ac06b812f1c8e031c012802b017e07d40f481f31cc2392472a929d0f7236b418b8e631ab6394472682a90a5e39646bb838588ca3cea0afc12f1c8e189c72c815f03ea36e20afc02b004a01ec33d80ed02be39249e983851cc6489c72884a70c2603bc4818e5508f239340978e47012a166c6e7415f870a398c3fb815e8b37189c72c867b0066166a0afc12f1c8e07a433d86271cb200cc0af859b8c5e11620afc4791c9a019c0978e47012a031c015802500f619ec07680ef019e1f9c3138e590b36396c30981330262046c0198c6d1eb6393c0e1855f091619fc0af4627870a398c309802b004a01ec33d80ed01de11e4726812f1c8e025406386370962189c72481e9262a531a313c0ef0f724f4c82e8d771ab5166e1c28e63095a00ac012807b0cf603b407784791c9a019c0978e47012a04c4063811b0b36396485686271cc1166e1c28e6308f2393431b86a2870b04bc099813118da1afc1c291750e010e162cd867b00f604bc09889031caa1afc3b28e5b0c2600ac01280ed01de391c063811b070a0fa41f590c51ca20cbc40f87e31b6e14c473047658cfa0ed235fc59b0cf6240c72a8133026231b43208b8c8d47184c015802500f619ec07680ef1206395423c8e4d025e) (ReplayFast.packedGroup 6 0x9ec72e84c51cc60cbc1f587531b42371c2cc8e531c92397c2dd81ad12b5091e13d8e5d040e00b472c89ab003e393417b87b91ab60aa42a98063012e091c7ad940722b218bc407916f052a395c2108ea9292e396ca598e62852b0104234908484f71b0c0168e59096e01c43dc8d5b1356007c72682a90aa601ec13d831d276e393c196862f20ee395c020829510c245bc3fe807f029e442a14ac02d1cb212dc196862f08b2104c14a8e5b1cc601ec038827b063a4edc727866d040e11da196c2951cb6398c0168e59096e01ec038827b063a4edc727866d003e393410389ab05ee1ee46ad82a928f63e7a13dc2951cb602640168e59096e081c03889ab003e393417b87b91ab60aa42a9807b065a3d6c13d8384865b26ac00f8e4d05ee154c14a8e5b01321ee46ad8063040e398c989881d005a396425b82a90b3601ec31790770caa395c72f80410a4644cc722816f02ee15d4724427b840e26ac00f8e4d05ee1ee46ad82a90aa6018c03b807b04f64504003835d06ca44cc4818e44863b3954175c1f703f6370a14ac02d1cb23aa4317801f00f600b472c8071228a26ac18f8e63052a0c7472a8429014212dc1038e4d05ee154c03b8c6d21463894722852b0a5e502c3b9803700720a5472a802d1cb2081c4d58553003e393417b8e251c8a14bc730875303f614ac21484b70f72356c154806318da427414f894f22650a7e03b807b02de05b41b98e52852b00b472c84b7040e01c43dc8d5b1356007c72682a90aa601ec9db8e4f1d5218bc2468f9f11a2395c89680410f4a1ffc2358e5f0a46146c72281f91cc1081e0168e59053e081c73184ad0d7d081e03d802d1cb201c414f849f1356007c72682f70aa61ee46ad82a9040e0a543518e55276e1a5a14fc29f1cc226ac00f8e4d05ee154c3dc8d5b0552081c14a86a31caa00b472c8071078e4a7214fc9ab003e393417b85530f72356c1548207052a1a8c72a802d1cb201c403d84a5096612ac72e8e631cb60c6c8a24295805a3964038807b259e398c14a8e61094a12ac72e8e5b228a1abc7544295805a146c72c4207805a3964297912f1cc100b6175801f1c9a081c72e831913560bdc3dc8d5b0552154c03b807b0f16119472f829f052a0d740168e4502da147c0ca82e71cc100b614f8295005a39543dc8d5b1356007c72682a905ee081c72e83190aa61e2c2328e5f00f607e40f58e611c92394c90781ad141d053e1ae807700f605bc0a7923e852b081c72e87b91ab626ac2a9801f1c9a0bdc15483190d86398c3c5845f1cae376c14a43198c6e3d7a175c4a91cb6081c72e87b91ab60bac22f8e3c85d7081c72e89ab003e393417b87b91ab60aa42a98d771ebd0a7e4d5801f1c9a0bdc2a9829f1cc612c4313429fa052081e00f8e4d0f72356c4d58eb11cc631b4920402d83ee39144d5801f1c9a0bdc2a9835d1899007e4d585530f72356c031801f05e60c6418883171cc6393c72a8097005a3974253829f1cb2118c1038e4b049a191c175862f0d421a743a9866d1cc2396c9d68c6f092e395a175c7b91ab626ac2a9801f05e60c6473183111c9e0c5c72a802d1cba0a7c72c8463040e392c18f84a7012e01ec4fc83b71c92394c33d81ad12161b542f3823c853f00b472e801f0622393c18c8e6301d626ac2a987b91ab63b2c3288e571d52250c72d4207807e0aac04187ad1046497a016c01f0622393c18c8e63135631b40168e590ca24b64754842d1cb61a24336820713f22b5462d8e52840f393c18f87b91ab6392c17582ab053d00b60168207052b123472d4207803e0c4472783191cc600b425883171caa26ac2a987b91ab6018c103832d1c95081e12693ac805b1ee46ad8e5708be00b400f83111c9e26ac18f820713f24a1c72542078f72356c72b845f008200b400f83191cc612c41888e4f012e0c5c72a82f313560edc72482950556392c72992ab040d11362f2908e852b154c3dc8d5b234a3b9a016c01f0632398c25883111c9e025c18b8e5505e626ac2a987b91ab618bc3228295089a396c2468e570082105422f802d23e511367318e4f012e0c7c3dc8d5b08e619b420d8689005a2b1422f8e57275a392c175829f859e2a62016c62f0962154c3dc8d5b00c601dc03d8c6d0556392c72993ad1cae117c3ea844d1cbe4554292915903ee391200fc06f1356154c3dc8d5b00c601ec00f8e5d228a396c04c829f1cb200b4254841b05561b0c7258e531cc650148988d6906f60bec3178e551c8a07dc3cc429f803e3974037807b096e03b4017865125b100b600f8e5d00de01ec239802d1cc212e475e80ed1c9e1b0c731866d0d861a144a3402d803e39744d587b91ab601dc03d802d08ca1b0c72f8e630c9e0a7c0f781f91c9239140ca816c8c9f0bec20d84a90132154c3dc8d5b00c645648aa845305f6154c3dc8d5b00c64c4c40e87a500ee01ec31794051c963e040b785751c922234924457585f645dc8b4402d8952026400f8e5d1356154c3dc8d5b0d86398c17d802d0f223b9c317803f280a392a016c7b91ab601dc03d829f03f607e472a8e45005a05b43d2816f010906be3ca8e52803f26ac3dc8d5b00f631b400f8e59094606bc317864b0c9e191473182fb1022215c1558e4b1ca6191c8988d6906f61a8434e8e5506e2391433287530e0207dc7308dbf1cb612fc2ba909690af))) (q (ReplayFast.packedGroup 6 0x3bc44c87a501b2034c068807718da132c0458e510232394c1b8837d018e392c071d1611d963962063c24d23a9022e00f87b91ab6044c59b407580ea22648ac8de10f4a1ff400280111b7602041488e5708c618bc83a8e5880eb007c08b8e5d002a391407787b91ab6025c0058e4f02a2247484f8e570f5636ea016c01504fa1c94a6a4015803e03bc3dc8d5b00c601dc03d8015022e044c72e8e4900ea213c045802d2492060c4468e531cbe39341bb85231caa39640f6830308c627ca016c0e31c9a031c0458075003e00540898e4901de1ee46ad80631ca60ddc72a81ed0606226404b802d1c9d022e00f9257002900b60718e4d0f72356c01682a71c96007c00a81131c92045c72e80ef01ae01ec48e8e571b761b143d78e6310e220e404589271cbd00b60718e4d018e05941ae8075225a20dc00f80150226392408b8e5d01de1ee46ad8063005a2444885916f1c9e2c0472a81ed051e0c0c44a83c90c5e2264731874f165a128433e8e5a82ab17142cc40e3a076031e00a801f0f72356c0718e4d103e1c8406340e3803e00540898e4901c639642978e6103de045c72e84a50a46397c2e587b91ab611b44a4807501de018c5608b9513720a0444c40e380ea213c00f8015022e39743dc8d5b08c636c48dc40c780ea213c00f8015022e397406b87b91ab631b440f862f291614ac72c925723e101d600f80150f72356c63680751c9a207c39080c71cbe146487d919d00ea476a063c01f0f72356c00a80751c9a207c39087a50226392408b8e5d01de034c068807718da11b40c187f71b76392c72b9103049a0e048ea407590ce1e9400f80150226392408b8e5d01de1ee46ad802d054e392c729808b1cbe11b40c185b31b7600e472b891d0c56393c91882fd1cb2128c3e080751075022e00f80150226392408b8e5d0f72356c291851f1cb239842318da4805b007c00a81131c92045c72e80ef0f72356c0168e5f0a46147c72c8e6108c6128c0f7808501c605bc1818e530c363952016c46d0306021200ac7b91ab639440458e4d0552005472c85230a5614cc2978e5f1cc200b43d28867018e3974252846d0b821d92063c01f01de034c06887b91ab601dc63681151c92060c0428f8100fe1954725803908aa439a016c0151cb2148c72f8e510116393417b87b91ab60aa400f80ef018e11b472e93d3005a392432a87f3030618bc6d940c7802a39642978e610a46397c3dc8d5b1ca2022c726801f01de1d9c3f8886b005a397425285c109ad00b644580151cb214bc73085231cbe39440458e4d05ee1ee46ad801f01de018c08a8e49030607bc2e183290446396c72983eb07da39541bb83590e9e16642cb84b30abe398c75486b5214d0056728808b1c9a0bdc3dc8d5b0552031c3d2884f225a00b40aa8319051a00542274155818e1e94427802d1ca2022c72682f70f72356c00f82a9225a01dc72e81190946112c00a828b06ba492c729402d818e1e94728808b1c9a0bdc3dc8d5b08c6119472e8e5f0632147c0168e60818f1ee46ad8e5101163934154801f01de01dc03d80c702da05bc4108084818f1ee46ad8e5101163934154801f01de034c068807718da0d7439280c71cc214a428f8e5f08ca1fdc04180851c96010414f825323aa395a063c2f70f72356c154801f095e038c0f78e4927a641744f680c700124b8440140e3803e03bc3dc8d5b00c6184c18c8e5d08c6038a045c07700f6022c81d816c81c74a0c00189ec8117007c06b8c6d02ca022c72c852b0a66522a045c16502de394400f80ef01ae1ee46ad808b0f4a3e0480a408b82ca05bc728801f01de035c3dc8d5b109e394c0cb8d691c960aac7c082a30c5e1144258864b1cc500b6257884f003e03bc3dc8d5b00c611442298463001e4f4c1738898803f26ac2a9802d1cb2081c045801f098606bc730401f84f639740168e5900e21ee46ad89ab003e3934154855300f6091c72a93b71c9e05543178f9f225a1e9407185231cbe1fac94240e38f72356c4d5801f1c9a0aa413d8e5d00f600b472c8071048e39549db8e4f02aa18bc7cf912d0f4a0a5472b808b1c8a07c40fc8e471cc20274293851b01da3d8c0714155811609ec72e802d1cb21ee46ad89ab003e39341758e4503f2398428d8e5f20ea0552175c27b1cba081c0168e59003e39344d587b91ab6148c2978e5f1cc211b42e0876710d61d92123c08b005a0bac72c408b84f63974103802d1cb226ac00f8e4d05ee1ee46ad82a90aa6022c72b804108d23b9c6cc80990c5e1afa045c2471c9e027c13d8e5d040e00b472c80711356007c72682f70f72356c2a9806300f6108404591590132396c25e93b701da395418a8653005a396404c8e5b097a41d2045c2471c9e027c13d8e5d005a396403889ab00f6022c22c93b701da395418a865281171ff43dc8d5b00c626ac2a98207003e393417b802d1cb212f472d80990f7e1f8c15484c31cc24ff440e832f07d603ac1238e4f00f60c7472a832d0e9e0fa41ae83ab0516391c008808b03850cb64d5801f1c9a0bdc2a987b91ab6018c103802d1cb212f472d80990f8e20fc44882a904f639742628e6320ce0b342618e6101d6091c7278c6d1b8e1a7c72f86650a2e1484809431d9356007c72682f70aa61ee46ad8063040e00b472c84bd1cb602643e388910552130c73093fd103a) (q (ReplayFast.packedGroup 6 0x395417c92931ca2397420f802c8023001c06680748017001c00f81131f2a3942003c015003e03bc3dc8d5b000e021472c80c7001600449e984a5094e03047308e631c9a146c3518e53170a3952005c0d31ca21ee46ad82a900163932008c0070f72034c00f81190022396c72480851cb200547228d5b00ee393404587a5227244b4754862f246e054a008c0151c8a1ee425684ab0021022e72480771c9a005472287b91ab605dc069801f023239440638007010a3964077807f0116001472b90770c5e3fa47cb4077818e007c06b9015002a39143dc8d5b02ee034c728801f01de3e043d2880b01c601dc72740e38f5a208c3d2885d01a639440638007010a396400f80ef20a2417c3178e6302b20cac6d083eb059a39541ac87cf0e9e199434d400b81a6394400387b91ab6002c54140d3800e007c06b807b107246e2063c007010a39641ae80c71c9a034c25384a11b89034e00a8e45003e1ee46ad8e5d27a6045c72488e31ca1031e1ae80cb002a391400f80ef0f72356c0058e4b018239749e981171c9239440bb94ad1f0103060428e590f72356c25284a71cc2398c32b8132810b0054722801f0f72128c25884af1cba4f4c008ce6301823982005c24d003e035c14e94950c963e6c72c40078016001c726801100eb3f2c00a8e45003e03bc06b87b91ab60a848828e4b0556394408b81130ca239747248daf1cb100460038e4d0016005472287b91ab600440b781771ca639241ba92688023004404287a51016005472281f11c8e002c0038e4d00ea031c72883ab1c9e490c03bc243056d004600580071c9a01d400a8e45003e03bc3dc8d5b00c644cc002803f1bc2392c1ae8196800f1ee46ad80071c96090400f80ef0016004403b87a5225a0a2c069880b01c6394415b8e4f051a00547228075075627ec0f88e4681a7001c7258241002201dc3d2912d0516002c00f80ef0f72356c031814f00ea226203bc0071c9609043dc8d5b007e004400580151c8a007c07780d918da01fc04193d902ee394c72493d302260a544f68e511cae39640d7842120ea145c317909d29524964650400780220054722801f01a61ee46ad807702be05dc72493d3033e1e9414a8e57000e200c8868859040e025c04c8e4f21a6396a103c7b91ab6007c00a8e4502ee39249e993d901de521c730851b1cb2118c94089ec800f004400f80151c8a1ee46ad815f02ee39249e9819f0f4a0a5472b805f000e002c72983f927b205bc145835d1195001e3dc8d5b052a395c00f80d301a201dc11f8007006e27b42108e58833f002c3dc8d5b002a39140af8011003e03bc031912d00ea22640a781f122163bea0afc011003e03bc0718e5102be0fac3d48011003e03bc3dc8d5b00fe0214001819e82bf038c728801100160054722801f0f72356c03a819f03e207e40f58e471cc239249e980850f4a1ebc896887102be39647588e631b160d74885907082bf007c00a8e4503d639249e9815f035f007c00a8e4503d639249e981f91cc21ee46ad846d2479021600f80151c8a07ac72493d303f2398407787b91ab6021482e846d247a39620cfc0e31ca2005472287b915de356a071c011001601d4063c0151c8a007c0898e4903d603bc3dc8d5b00c63f52008c00b002a391400f80ef0f72356c03182a9054e3944725811702263974724817703d601d444c87a50022001488c4075812e025477d4011803e03bc3dc8d5b1b76020472b84630c56017c9188e5880170054722801f01de03643dc8d5b00c639540fb80111ca2045c0898e5d1c9205dc0058e4d06ca3e7403a8e4a80170044728800b1caa00b63dc8d5b2206392c01f801f002a39140898e4902ee045c72e81f701de018c8ce8f4f04ae393c901916f1399004600587b91ab6004415582a9018e392c1268e4c8023007c07787b91ab6018c00a8e451caa07dc01691590ffa1f4c0718e4d06ca0544008948081c7002c3dc8d5b01c600fc7258197849a007c06b829a81c7002c00a8e451caa07dc3dc8d5b00c6007c077802d11321e940458e5701ae01dc03d9133249239246b480e31c95022e3dc8d5b0082022a016c00b1caa0054722801f01ae034c03b80970132000c0068e4f1cb600b4725824f1dfa395c063808b0f4a44b40a88d691c9905461b2828a818f007c06b87b91ab60aa414d8e4c8117007c07787b91ab601dc03d829500fe4f4c4cf402d801600547228e550f72356c155802d1c9a0d9449c402da54a002e00a8e451caa07dc00f80ef01a61ee46ad807706ba00b472680c7012e02640058e4f1cb609540cb8e571dfa392c0458e5d27a6045c7248e5102ee0542045c077012e393c12a80991cb6007c0698efd1c96002c1ae80151c8a1ee4265808b1ca2046407187a522725202071c01f01b2038a0a8c15122223e020cbc0c70016000c1ae80151c8a07dc00f80ef0f72356c0cb8e51022e044c72e8e4908d205dca078080832f031c04b8e4f00160d7400a8e45003e1ee46ad819727a639241f691ac832f065c4278255003e035ca088b0b033d065e3dc8d5b08d2321a063c0151c8a07dc00f80ef01ae1ee46ad8063113245643d287ed22aa065c04580c71ca2395c14a82ab1c965254a02819f9cb218bc27b4197802a39140fb801f0f72356c72e93d3022e392472883ed033d031e00a8e4503ee1ee46ad8063003e) (ReplayFast.packedGroup 6 0x234a2a8c5772125146618a867d264911c637b89e887f307ec3a987c4826704cc475846508c21174711413382660fe423584671c590fe681b846d1c3d04ce099903885fb0c5c150404da6aa2e242388b770a8a0bf41dc804d07f2146217ec2fd17161c743bb804d26aa2e242388b77106a1dbc5c185870b621c2c5b685811d0d0bf62388b770e9e0bf42f2855126aa2e24026847116ee4d4c46f8897209901369aa8b8907f22d642388b77042e29442f28585009a17240268b8b05fa11c42a88b76809b01345b040c9a3960bc2026c47116ee03245be85e526aa2e2402684710309013621c87770b0a084c9c880bd0e9a04ec0268e3f05e221e443d8261114a237c771861e8193183444088750bca0fe45ac847116ee084c9aa859b0cb62e0c2fc88df11c2225c423861b0eee1c740648b6d09d61974a17843302764e4457885cd0b0e1dbc1dc8ef1155517362e6856b099611cc24a461ba6aa0daa306c5e511ae17e432d8b828bf34d548788b888bcb11c45bb854316c114161d680bb1f410fe61fc858708e22ddc2828b8b0aa3162c9a38b6c8a0b3f3c1fcc4710aa20fe4282458d8d5a35922a8c55116c10fe64be897907f216344f58b888b1b2e2c2cd847116ee1c242c683b91dfe2a5c39443f98e3a43042f283f90bcf0f4477f43f98e3a43043c283f9045242bc6ae45e586721e142058d91046a0f5a2c6c8f5171515462388b770a9e15442c68b8885fb161c17e45c996b211c45bb8b8b12ee25ec9a985df11ea237c18383b91d8e225c2e785cd1e4a0d247d68e65107e0ebc957869c8b3711c42c28b768b3350441d742fd97160bf42cc935517111666393836b0cc50bf62388b7712ee25ec317865f16c22e242c2854f26a6237c44b88f50bbe0c1c53e82fd0b9e51e47d64597842e151c826458d873229422bac787271a05622a9c4eb285e15b409d90788a6708cc2f745258bea407a28cd47716b113de25d802c88e314645c484f708e2134c4bc897d046e08ac6c78ee08a3311c43c185551ef113de5c584710f063de42a08b610e4e0dac5be843926a6235c43a865d13ca2db2269c7831f0d11c62708b6109a611c42a48b8889a716942d4847117121e0c27b84d311ae228436a897912fa448c57885a70a32196c12e8b7c8a332aac5c18d6306d62df227bc69108e22e242c385a70f9a2e2a238c66116fa197c5c18aab16c2169c5c5859d16da1c5c2d485a50b0e1e0c4bc897d09d6160c21c84f70d221464528807d0a96142c43c88a510b63bbc2388af109963b7228cc5870e2e169c5c58b611556197c5c1866116fa16745b684eb0b0613dc34885a90b4a1e0c4bc897d0e7617e45a78b5920122bc4891918489ef10e42fa870f271e142c2a58a510e7617e45a78b59203e23f46c644d3a6a6169c5c541338266410a0a7c785029d09e602f8278899b110c02c8498898b024c03180f11d65127e1528fda892f1c8429d444f80ba110a216c1130479107e2538e7287f73d0477b81771bad0f1e86f8368876f0f2c1a489a687171c348cd438587a20b9e1738f42870309a41b9437d8b623fda1bcc4a309a50dce4678749114a20bc1b943758d1e09ac450882706e7416c30e407780ee1bec4c84371872e1564a0d4345a18a0d12196d2470d0d0c660f081cf1316079418c832d26d10dbe00b8f1311da2722196d0470aae53b2195c4a31b5d0c760f5821c86330c6c10781e1039e262c18c81e5039602749b4931d224e3d2c362811886334a7404e81e0860b05fc7aa42fd8a9e13342c68a7c85df0f5c0ad8d8e85d7192c79142e78ef610342058d710ed90b8e02e863908850b8605182d10d810b761c9919285771a9c6b242b7831a471c7fa816c85470aac979429f89564f4214dc1e100aa077a148c05b233d0a3e09689da851b1a9c145c71d21d9081e134820706b50a06308807684f70b0c177425796d22a945748d6316d509563528e96848f1aac94b41af8dbe41920cfc1af033e47e20d7c7090dba1b640d78c1916e22b4c13483551056229430f843917dd081ea1f861e835f1c24385865b1839067e0cf87090e1630743528c210cb61c245b88c190e122b4c34586dd04d23f7a0cfc6ad0e16302c385870d173e169c96383e713aa276438382dc832f19447544175814212fc9f4415f993a057c74f81811b25057e0bd81751af105663c39364829f0ce4205413391d611a471740e38e061c643c090e91f8e0e2c205836f165d034e04982f505a2419a066cf0d05c503265fc836a818f0b649228354818320a476c408b81fe419a042c2c30d0d01ee1bc83fb0eba0fa203bc4850d0d01d63a0860c807312940fd8898805b0c6c9f6401f81fe239200ac1012595004604d80b91819002e23f9302800f00441ae802d1c9a00547228007003e002c8818e4b249a4a3a005c7b90016001c01c801e80231ee40058007003e004401cce5102320bec7af4011805a393400380151c8a007c03a8e550022393c9268e4b049a0aea008c0751caa00b47268011002a39143dc8d5b001639240bb801f01de09541d58e47242600e401f8e4b05c209c203ac01f022e39740168e4d0022005472287b91ab6002c7248177000e033406480ef060e248c731807f0f4a37942e4402d805a001a008c00700223934016c2f7060a1f5a008c00b1c92001c066801f01a21ee46ad807b0022)))) (q (q (ReplayFast.packedGroup 6 0x4b1c8fc84e309a60f8c3539311005212622a9c06d265d14362ad82330efd13be00b92b10d4e1ddc37686ef01521bdc3b58ea10d521b54107831323d513b605e8e0103c611cc2b844718d1e1a2c58943918d4e47e2181c33f02120782012c0250e7a1d045f784f30e7a009439f8c050e824dec5f7421f802e26440e99361090a0eac1968685253a1394057c0af093107761618d6d0109057e263923881cb1c04036c017248d00965fc87410e7e2fac14680170e821cfc5f5877703ba0c0c422821f063e1b54265815f17ca03945df87450dae0f841f1935517da15140128f4d0276161c3b587150dea4514341810b00d90c0e3a081dd0dc61b5c46c88330e562fb46bd865f07720f7c55f8be921ae2e4a10fc7410e7e2fac0728bbf0f720fba0eec7410e7e1a9c5f5415f8e3a1de43a0873f17d606e40af85ab256906e61f086bd0ed9057e00b874102be2fb43bc80e5177e1cfc5f589b30dc61b5c35386f70cbe2afc1dc83df07c62fa45c980ed050618441b4831f256d057e00b87790e8203945df873f17d626cc36b86a70dee0ee41f180ed15761842072c71d0e82038439f8beb07a21bda070c5b11f5d01c61ea859480df072c0ee406d87720eac94883f080d70ff48684061802e02f49c1833306764e440f188db09ba28e423f84bf0051005e9aa8016804b1b5c37090f8802f005c58f40198f0e457a00bcf1300d63cc400b806102de06e401280190742052411c894280d7005c030816f00da01ac01280190b7615741d0814902bd01863928390802f24640dc80170f0e155c823874c802f24640dc807100de01b400b86cf00c226141c98e0f1d4a11c49bb83b906062722030cf310b0a1b3c00b81b900e201b482a80611cf203842e7853f09d213cc4d88faf13ee2722070c1b91e621614118905511ae220443a80170b0e03847218553136103860dc823101ca03843b385b9034e5392030d05511aa20c446e88af11ae21d43868585002e2424038806d00c21cdc3e2850d136213a437286e909de13b472189c9043e161c7a68e8911ea177c253810107860f1444a911922aa112c784421f8e1a005c038806f00da14fc39089bf0506407c10f8fbe8e6f06e409d823112850e460dc806f00da0d241e583908e670a9462945cf80e201b4807436f9c6e173a112c5850b16154a10fc75306d102fe11280bf043d06e60dc836f26aa0e921b7c017127e25ac39b82691376196c39983490e66005c49f896b0e6e09a44dd870500de01b41b783b907224da473c436f83721ccc1cb8017127e26fc4b5873704d226ec13289591d9a27241b786910d261fac4e1473783721ccc4b583971e26005c49f807100de1cdc391865b137644d479789c30d4a24e239bc6631d9a0daa399c0170f2227140dc87370e661ce4038806d29f51ea605f80808f231e440dc43878b06154a0dcc387128604ec9aa8f1300da01ac012801912d605240dc8541128d0e1e9aa8f1313361ea448c8213002e15341c3892513090e1e037806d070e0ee4a3b47a99246084c9aa8f13002e266c4c28949124a15043d44949a6aa3c4c109899b0d9e24964b5905511c2211c79483f504c20c7c49249479bf216142ab8f308f534f542c385a70f51250e036806b036230cc48c491d923a3e3249cc6090cb12496037806b16a1248e0378ba2923b18dc7c947ef846a1fba488c2c90769240e02e901091fb0b0c9b683b30de61bf41a4820f0e9a47ec99743ad875a1c021c2c3d11fa20e1247bd4111acd23ce7c187391f1523ae1f3815a85df0bbc1eb828a91cb0f7c37b48e3964a30f246dc09d1c4110463a5841091a720dc5f948d1982e162c6134167a31e003c0b348cb8126026473643298b8a0ca2448c4a109a2469c052488d8846154243cc4a709ad13de3bc84f690bb0214260932e90b7015c13b461189ce1b52160c61105821a0a42bc2c305d90a7690e8651006a23cc06b829c82a307dc1b2892502a120fe04f8d729077025490b4329894204041949206907317d4134861e8f2b1e5484548378a922ca2414ca9d155e099c1348af483bb05140ee482189e614e240fc6fb0d01204610581ff259a2f5a407c76d1ae21dba401c03d01f205f403f47ff812e0bd48ac47fd9566151455c47f98e32482c75b47f78ef653623f5c2c31d591f5e05e8f1c87770eec599868d186d0f1e1e383f08a87150c2a390228a87291c2a18a4a8fab152439747cda46645243fc47c58a8a38e23e0c8931086085c8708e9d0b9d1ee61dc828c8f53005c4c2890113911e661f891a123191e565c389048f231c9c1ce478b80be33123c0c0f128491dce321907489ef1dbc50a84f71b550c0e2c388f485ff0c0c17f8fa68ecf39e4a7b44f7822a13da15bc127056d054618181508ecb07ac8e7441d8b0a10723aec0f31ec11cee2538b4c804f1854013425d8c2a097221bc73d086d1c6625494c886a71e1c1a94707894623da0cfc5bb033d1bde3bb93268dbf0b9487246c1821e3f3235fc1a523ad13660ff84d88d4703c47b846a186720ba234fc03b1f911a6e0378ebc8d2f1c748604689812639aa33dc09b206919ae3c290ae8cd31a2c3344657975a3fe2143c45b050d195608e8dec8ca701a46f4464f897e2f8a323c68b207919165fc866a8c4f1a3c6b7460d8b0630b22fcc6650051179602d90e68b93068c8b3459b85a2) (q (ReplayFast.packedGroup 6 0x26ca281c73f1e690e2e05e8b2e80630e2c33a8030871723741c580310a92295a1c5c9bf030a4dac01889bf11ba0614386872b11ae228439f87590d1a0e2c28185831be6279453949bf806213f44df870d15621caa512c545149526fe580803091bb1534018c031137e2adc5c88a5b144a2bf446e804c944b00c44df8a5b0e5e235c413804d1fca04fc2d18ad516260d5c0e780bd0682403411581e0937f00c4386872911ae209c4df8a2f14c6289451f4a63806226fc531804d0e1a1ca4558c8e1108e235c413898495532b6c76c8b30944b3b6402649bf80621c3439488d7104e3abc02649bb84d23d92018c031137e289439389bb154a29624ddc9bb148526fe4df80311551237639788e1108e23748cb8ab095532aa455ec70508312ac619291af04ca0ac40be8ea295532aa439788d711ba23844508827232e211c5588ae30fba2bec5a58325235e0d6c0be82b095632ad4547900b153d2aa65588b4313762e3a4dfc727154a00c45548b4b137e3f944f2840c95531cbc46b88b311421a2c4e4c5f715ca23024ddc5f70d1609a4460499ba12600a2018c031115f1c9c552445588aa198a2cbcd9f115e28e2018cabd13361c3439488e1108e1cfc4dd8aa90b2e2bb44e493dd235e160c109803116d1165e526859716e62c162c48a3b81524da22cbc70d0e52237c44b82170b2e2c142c384cb005228e24ddcabd13361c3439488e1108e235482c88d7104e1c9c4c281850f0613844dd8b591476198a55ec25d0e1a1ca446b88b30ba1266e4cd870d0e52235c4508827157a22cc34585f70fba2b965a88df2957b2b9455e8b071db22d5a572c7dd029b0534550826715c92be62c28af8937f2d2c52c89bf174d2d665c08eaf150d266e386872911ae209c5308eaf16ad16de2db899a8ba31a2c2e885f718822d46130843306bd1816300860489ef1c7427b4879820621e22cdc0f10b3506be36b81ae82ab12940aa4b4f82023422110c10104410cae07c832a969b1e1c8654b378ae22ffa50ac7791429232e04a88ca8b9b16042e64b2f8b0a3c02596c5851c61127e17b849e81c70e54071474380c644ca069c0f501a5107e17d841e854700fc15141af8e8606ba170c31f05c12ca607f920c802b07bc00a415583de0552110c1ef04412c9608a8eec92733f4449c4b1f975e402c57e435fa29e0d7c7004b13809a38a411d4b0b9b6a1b6c23d4b018a9a152452f4af58b0a30a2578c585174d2b562c18ba08c33161430c43e387c60f8439b45b59aba16d41eb4031839e53948138031025638d2276c43309d92aee2a28b4895732a1c52c83bd14c12ace0e88ab30afa1bfc5ee4ab383a215fa557c58517a1056e1f1815a924b1da449249f78a9a27da2d1c585175108b611685a287f312cc1fc4aad955a2bec3458afc955b1a343478bae9557016c01b496b867225aa552cf3d06d52a762388b110d1a2fea3abc7090ead2a66412883121691b86370850a8117415447088470cde12cc7888ad103de022a54bc70d068604fc2a69444881b160c5ce41a18342069c2064a918b0a160c58c4a83816a126253fc05700b60792359c90903c90f961f286b3219d29f609689de8b47168c2f747958e4e0daa302c6050f29294627284dd01d9285638f83e70b5a1dba507c13b0b4d27ee34890ce8b4f169c76f49f78a8a29ea2ccc3490b3127ce1618f748b3316647324275806a008413a41c989e607224f4c1ad032a0e324edc3db07ba03b24ecc2e910b60bb24eac4df01d927360548bd693933ec402644fd8a9a13f24e2c7090b02162c7a645a79f8a5392038c39300e113de2d3877909ed270e1ef8ede933f0f544cf49bf8b0a3f924ddcef315222b422c4c4e1270628e46cf805f233113d627a85889373160c5ad4821a0562c422cec59d104126ce3c1935692eb162c4ba49b18f0e08e420745758466077a1a9c239286615d41a9442b885642724d5c33d21a9267e38f839305cd22c644f88b11bf913de27b876a933716d407649918ace1fe24bec97d15452436130890c930b3d94a1e8261027624324bec26b152524369c8890d270525ee831804c92f30b5454949258ef616b41a38d6b12490d1e19e877b068d25de365923492d70f447e8877b1e420bbe34b82ee868f16544928346907f22a4404904e802f005c41f48db802e236a1c2c017070913de00b84f68bcb005c2f2480f802e203a2bac0170ae90b9e00b82e68a0b005c282432d802e0cb20bac01702e90a3e00b828e92b7005c9a14589802e16221a2c0170689091e00b824685df005c1774011802e00424acc0172289255600b91d49293005c77e402d802e00b23e1c0170f85251e00b91729287005c819493f802e2ab249cc01720090f5e00b83d6924b005c6c74923802e35c248cc0171819242600b8954915f005c5dd44db802e136a149c017052509be00b826e8697005c1a54845802e4252335c0170cd51f1600b8a7e8f73005c7d04791802e3f4a3bfc01728d11d9e00b92088e8b005c9f54739802e4eda39bc01727bd1c8600b8dac8e2b005c89146cf802e4c42308c0172665177e00b92188b9f005c94e45b1802e486a2cac017218903b600b80ec806f005c01b4571802e1c7427186970eee1d345fc86f30dde174c2d080ed09ca02cc87984990846122c22186f71d420eac481455b802e138438e86970b4e) (ReplayFast.packedGroup 6 0x240c02e949b15522f0432b811311b51dfe7f082c90d4a008c1ac83a707564f243bf829b0daa1d2c27a45338c2a1c9c00c80310372008c33186091fc21a947eb83ff1dd611fc48443038e4e185433141b98eee50546d19341051a1bbc96a8ea103720eac18144838f0614cc119943726d205143e284830de61bbc48f80b314492aa6221844f213528965ee8246942302e47154483893212740f28483089d25b6241803682bf0df49bd86fb02bd24960d681a727210ffe3e28145123d0e163bd9341070905160e5814503bd05760ba8aa8803300640ae892507fe0ff4a3093830e9a0eac1278291260924960ae823100321c9c1d0814e82bb006405e81e106723bfc1d59460803300640ae8184923f1d8434182c9006d1f160a3909a84bb1c9c56b900b04af1534512422d8d061a047758ab082bf12144898ff7039e2acc0af415d8e4e1e1485f914b045a08a411882350742091c85c815c845b1e1485f914b045a0f341e78a5104ae0364059833d02321f1456d81e484af0f3c8a584db048e42e2116d3510de61e1450883b1067a071c3c290bf2296091c85c834482b3247c6a14019a86608e430a84e11366134c2a08159045a1cbc00c88d6845b25b42d589251601056605e8eff0632387200cc25d047226cc2a08787217e134c270874d0a6e1bcc5ee86750b0e50cc11c8727074200640ac87c5067a0ee41168ff104ad2cc601a8e70927324e448c4b2d978205b41a883b095f71c9c57d8a12805b00b43bf86828af31e142bc488d84c22cb2282c2c3111a382499483b32572141251dc4e10f061a9451d86d495070b0c4c24939859224e225dc6a109762d1a2bcc4850e9a1bc437785790afe244c10486ab048e294454148f7a3764da437986ef1661087e15e80ec83bb37c447b9462810b121404281dd0df6087a598c2c3265221749d384da956f10e455b4b2da6523eac2ee4b1f8c5e198a39bc3cb0b311b8e2db8fae8daf3ad436b86e31ff908b63c39319045a17bc379859f0e6d25b63bc896c8c7f17d431f422d8f0e08b24d5c78513552236307888c93ff160c4ff46b39f1e1aca1fcc30707f11ac60808f688cd71ac43354505813a141248fc45f1a711aee3bd86ba83432d340d0891e96271c7476b44bb8ef60f4415e8eff1e721b3c35884bb1c392c062ca890a803326c400c83cb07411b661c983cb029d06be0d786d923352bf68a1844a95f71c9c4a687e111a52846207942908150e1e393866284af220443a88a11ece0e1c12b8c1906ea2c8a472c31b081d05762ca84db081504e638f88e4826f0d240e5814502ba04dc09c489181ee224247bc6911d211ca638f83df11ee3b6a370c6e111ae1ca436b8a108dc321d437043b787260eda57cc5ef0a2a17c2578c52b20592bb62a08bbd04620e4c75d4ae592d61e5256dc1a3074125de3538eac8b5b0f4414643478f0e0d1c4b685ad12ed200638e88011e292b5610480ec8dc31b8445d4abb8a9215345384ab78a92197229fc19b0a7d1dc675494970d0912ee25d84b90ee12ac623f80ec916322c43ee463f8e260a0c31f8d62955b13cc78a4aa989821daa53fc547184d27b601f89ec94c7294424a4a5b848e1a0a51fca3f22950cb601b848906591b6636c8f2c947f1bec61a49e58e7a1d0461149c9978240344cac20b076126161d7917d07d1243604491670be123060758f1a8c7717d431d88ab0c3922be85b854921751aee38e86bb21b5223624186868b4b1694719447b89d611ea439c1011aa521162d485a50b2911be321846e89eb182443984f5006d1ff6754949726cd1d663ac854b1481191601984428b4706d492842eb9e9e0bac756438b8716375a2cecfbd02f63bda1c5cfb708c63eea197c2f7065d0e06079911e85a73ddc74082d31f4d0cbe07d82a900ff0cbc8ec807e844703e4111425f8e4a155c0b2859c8477184414d415b914222cc6f9901d04bd01be15587428063056c1c0872700de08ec1b5806f006208cc0ad8381009a2c7c05e84e109a630c40f0888d147101be0ad838117521c9c2d18aa502b60e040188995009a2c7c7a4806f071604ec76886e91df201821c0c0310cea22bc1c0874702b619143fe8af115762be430547fd8c8a0e043a3815b15e217dc57c88c08c8b0e043a3815b0e4e19145788abb200e1ff2322c72f11ae22cc450874713922bc21c0c8af02b61cfc39386451fc62aec34583810ff919160ad873f0e5e235c47088271176211c3458aad171e2e9c5a5838b1bf21ba409d890d06a9056e422936b0c8a056c026870d0e56235c41380271551211632281848a231b94288464582b61c34322872b11ae23844138847130a0132322c0310cea056c018870d17a6151439480bd165a13ac3228bca89db38e432e813b09d9056e3938aa502b5174601492f882b700c42e8815b00621c3439588e1108e235c4138985108a19d43228b731fd62da2422c68b0e56235c45988a10bee25cc5a887dc8c8b13cc21d88450c89056e0ad80310ba319d40c2415b8e4e2a94018870d0cea28fc39588d702b62f447f58bc882b722cc3938a190ba101be05e871d1b461a5c271815b015227944848a5128c229fc037824f0b2d28fea21870d03924bec38a938304c21cac46b88a1104e1f747b28b568ceb155c33a49e5a84e1c548fa80ec937f3bc456648dd8b0a160c60446758466))) (q (ReplayFast.packedGroup 6 0x10a46c18ea921463ae4293864312ce1792142c6470f4d05a608b8fa905f604446eb806302163a0401d8093022a3d040778cf10a5a3edc25881691f7a11942d987a50f4e213c59488990f663ecc0f781e903d63efc7958ef7050a04bc088811501a219a46ea872506fe2d644aa4669825e034429885290896104c2f246578126375c03187bf0c8f1ecc7d48285a4663dda0b4c1151e8205a40f7827583d63efc28f8ef682d314b47db84b1022e3ea417d81111bae018c0858e810076024c08a8f4101de03546e687bf22de1ecc13a8743100605bc1fd84471d7205a44ef42758222375c0858e81007604547a0811701de28043158647050a09d2323c44f1b063ae2296c1171f520bec0888dd702163a0401d8093022a3d0407780d901a233c421090a30a5a146c29185171f7e3bdc1fd84b303de1d0c3988a010236094c512452d822e3ea417d81111bae042c740803b012604547a08cf11f7a060c323852f1dee14b4256848d1f7114b60f5842101de03443a187311402046c2968a248c8f04446eb81151e823ef40c181171f520bec031810b1d02024c0778fbf0b8612cc0f791208b43375c7dd838b08d241d47da44479e82375c1fd817d24c63ae21bec867124d0b7e2198e00857f0afc166818505be0df422342df888e0b7c1ae877510fa004479e88dc888f0b7c1ae82bf059a2ebc30d88dd00224d5443e42df8c8e4d54481887d0b42203415f8ff304ca1d1c19284470e563dac36e8f0f1056465c40c8b3905620b6c16f898900761fea223c32504ca1d1c46b88e1102a209c22382de8b431684323c2bf0c330b345d745a1920616844f5887c8b433fcc15f8265059a3a3c2e98618857f191c15f887d1752168446e42bf95220afc4b581cf18362a4415f81c50fde4cac32b8331057a518232bc1750bbe28e2323c9eb057d181e0e78b9e857f161415f45a18e8e168215fd3551522270c15f8011119e181c43e89c302be073c9c08657185e071409d8647042650f413088272706210c36342bfa6aa2a444e182bf130a181a15fd35515220afc4e145a19fe6401c48142bf8692454455782bd057e19a46d18ee50b4202a40e58a5114224e0a334caaf058602f4334826127060cec054828d00522e145ee84bf0e7119a63a3860b12f62dec334804c955f1d1c8a783b504c2073c3058ff293872ea45578bb717762ea446e81cf13863b7c0e28af50772084c3cc4bbb97522edc46e815f00612ede2c28c26930b195c43e81cf27023b7c0e2813b0772084c1f88843104e0d6c134898495232a445d7c15f030928465088596888f0d6c192884710123bc48d782b102fa07b42c28446975b0f647fa4bab82e61f221c7c34b071d2ea63308aa49743262c3278684973f23f49a34b9b9abe4ae49508a110aa52e562fb83be97270afc1648026884f109c836874904260c7c41793911c324e0a5c8caa50cc50cb615e82ec83a7074c196451190f614425c6c78726892e2e086910e971300f48f7429f882e0a7c579d0f7014d24b60e394a4863324b418c46378b9e026c18c45d3868a0612228d29908a2406c31b8fb4868b4e5457982c70692174c7a883cb038e11fc1a2823501d92bce7eb8af301c6198a579c2bb01c60daa54dca9b17123e947338af2842b08545464b8995ba3e9459949878e4e25323e0c20f0e710da63888369130e231a1abc585027e151c3e0827f904e21d41ab86e904fd2e161d893290f1200a209ac70104a604d44a44b83824e10942f2449f8482127c1529116954307940f081291e9505360a68aa116ae0994583497b8c1625ea4bec0190061247e48f897c96fb4a34552827296ef149c84e48cf8b0a2eaa1dfc68b077e3cbc467843304c222dc1af4b6da6ea057a5b5c6f307692d86368849c945715342a28a2a96b314a429882528a5b14b4293825283bb235c46a888120b207725a8c4a121c52d1e22d8378968b44e442784af230210125a1c041010243ac07c8f46960311b423282a92005191600e864495f70bf47918d7a8ff703c49e187fa95b741a45204ad99f6e12bc7df4ad7a8222e6c1d74acb92c2437471c434d8e4a0d32558ca510931173621985cc944b017c01b49138c06244a4eac73d0e8230624e4cb370b162f9a220ca51093910fe21f8441069526de11980bd09c21f148d18c308e532bdc39449858b0a2b624adcd9f147210cc23989b6923f09a41338ae6920716142c18aca8f3702d408c4483890628841348a348eff3bd45b1434d869a2d12071c3490796038a32bc58516f1181e2c28bd48a6f0d241ef93288a67296c12382c715621a02241c26b20890fa608b89d486cb139c059879a829b18540a6428da542126212ec2bf0c0d00be1f38a508037006c0178443187d06e63bb86a7282a1bdc3b5820f14a1004600c8031002202f442b80a906664ae46d18a830dfa4cba0c3c0a92575004639380190062004427084dd09ca06e4011825d07462bec0c341b98372368a0c3c4e1030e1b3212ec4e509c21b0c36686ef07fe089c11641b9851a1bcc1f14011803200c4393861500221e0ca1b839d04e64da424186f30dde34cc29b8391139226146568f4f19e206e468d836515c62a7c1358a8e837323041f48bdd12b5004600c8727006218541ce85330cc609747eb847f0d4a1d847f082c91dd63d3c0dc80230efe004448c855d093a) (q (ReplayFast.packedGroup 6 0x49c383826d93be3ed20aacfc104da3ea40898f4100d2034c0858fbb04ea3694435886705ca222c34c815485cb034c8aa83c084eb3d04049810b1f76034c358426d812601a40858fbb01a603bc17d88790d6221a47a087b3021a4b9c6eb40b581063edc0348fbf01a6042c7dd8109020e3ea47a080b51f7202641368fc105f61ac2136cfb90836041c7a081091f5204146eb806902163eec7df80d30d2209d41368fb484eb12940208b511bb221ac43483290556212c42f82f5087a22c492e426d9f72106c0838f4103de04247d4806902163eec25280d301de09d47d3826d0ffd09d602c8fb9021204140858fbb04ea0a54172890e852b375c50089ed1eed09d620d810b1f7612940698932816b042c7dd84a501a603bc95f810b1f76129406980ef09ae041c7a0806902163eec25280d310d6219c8aa80b513de005205ac1091f520bd47d382fb1f8204146eb810b016a3eea041c10b1f763efc252808304ea3ee42148e81020a04246eb8fa905f60bd412c8fc11f4e21ac8b780b5816a124428c8fb514020a52214cfbf02163eec25284290f7621c412c44299f7e020c13a8fb9085203442d08dd7021e04347d48f4105f60bd47e08fa70cfa429c9198d831eee3ae47ec824f155516860858fbb094a17ac7d481130b4117ae069825910d645bc34f83211b0116860858fbb094a034c07792bf1e8200ec03980d30b4109d60858fbb094a034c12c886b10d245bc425885f0f6609d47d481090226043c7408f411bae00ec2d0c6a30b66168213ac10b1f760bec17a8fc104ea3a045e3856884eb04146eb8fc101a6042c7dd84791f6a010414a841724ba10f415588b08107042c7dd8fbf094a020c7408105020e09646eb8f4102163eec06980ef04ea060c2d0c3fb0a57148c7de427580c621ac433916f002a000c040425981a6042c7dd80ef09ad020e0858fbb1f7e129406980ef0126020c77b806503f241ea041c10b1f763efc25280d301de036406b80d104ea3d0408692271bae3ea4031803b08de3ee421485a110763cac2958259010514ae6eb803b01a603bc0688a01258a04bc678816f17821c94291852b1f7a17940c08eb88b43034c0858fbb01de481a2b4c4791f6911be6eb803b00c63ea4049810b1f76129406980ef1122134416888671f4e20ec01c8f2b07563eca13acfbf03de024c0858fbb094a034c077907b0426034c08589b50a4617aa069c10b1f76036467880d31f7a11b423384611bae3ed47db810f020a043421084791f523a047a08fc10b960bec2b48fbf08de07bc84e82750a56019477b456982163eec0698fbd08da375c0878fa908c23edc2338fb508f23f0417d84a7021a3d042e581051d02024c077852f1dee01940bc81eb224111be0858fbb01a63ef42338fb508da375c02984611f6e1084334427582163eec252809301de405a069c27502163eec06c80d308f219247da85230a3616847548ef71f7e043c082810d1f72241c0328fa91d023d0432187b11092222c00a925d02aa0bd4332874f0ad23e9a069c27502163eec07780d919e23f043208fbf0c8e3ed483a84210ee618bc237864d0a46145c77b806503f2195c0698fa902263d041fd85c50be63ae402e866981a21ee2069c0d101a63a0402c87b881a7042c7dd8fc105f60c7c7df81f900ca129c07780d919e2024ca4383f9111e3ecc34e8665074e3e9ca2b80d327fe04d4500465782163eec25380ef021e04140868fa91d023d0417d80932276190a323c6411f7e042c7dd84a701de11a46eb810f020a04347d48e811e82190c2e288768c83146c13ac10b1f7603bc1c58fb7021e041408680690946116c7d48e811e823ed404986430f621ecc2178fc105f61efc00a8274885f043c7d4806902163eec251810d1e82041474080930c861ec45948fb30f7621c442487b301de19047df842f1f721c642af9201131510be0878fa9021a3d040828e8101262ca47d980ef19e2108c2178fa705ea191c3df8f7703d645ec0cc8ef68c83043c7d481051d02042c7dd810d1e82190c3dd8871094603bc2e284d4885f19f41d3842f0c82524a323c0451016024c0858fbb01b20bd49d18e95002a19947958fbf0aee122a321d2331b063ddc75c81a522f514b6255847688a311ac2328fb502d311e47db411b8a5e3eda08bc5191f4d042e08586c31f8104564ef9458821704446eb810b1d0200ec08a80ef02d214b47de811b1f7e1144a2c811701020a1628f83fa822f11447db84b102363efc08b8fa905f604446eb806302163a0404981151e8203bc3d28285113207a479544518a5a3ef408d82538a363efa08dc52d1f7a05a408b8fa905f61a440888dd700c6042c740803b012604547a080ef096607bc6e687bf113245548b787b30fda1144a2c86430e86046c75c92891bdd046e08a8f4103de042c74080930222375c25980ef022e3ea417d852d1f7a05a47da80631b9a45bc348915508a25164321865701a233c402d85231dee145c290873104a6046c01b9301059a43fa321c111022a148c1fd44519bae1a8c1fd852308a23eda296c0ef0222042c74081151e8205a47da8dd7007611ac96185b2850b1e9c3d987a5022e3ea40888dd700c6042c7408093022a3d041428b291f66166c293c3ab1f4d0a1608b810b1d0204547a082850f4e1ecc06c80d119e212c42568fb71f72) (ReplayFast.packedGroup 6 0x1672001c10b1f76000c25384a302d23f02041c3ad1f4d000e002810b1f76000c0418fbd0a36147c7db8ef70236043c6eb8dd1213e04d2087c11b1f6e034c077810f021a3ea47a081eb02ce0bec2178fc0823705bca4d816f000a375c0b98eb90256277a041c003000a150408d8dd70106060c2ce81811e820dfc88a8eb88237150400286f90dfe0344029811b0a7610843dc411b820a3a0402980050df21bfc069810b1f7603441bf81310a5e17ec7db818b1d72010c8848fb908461ee2041c003000a042c7dd8dd701063d040f98ef70a5e3edc6e887f31eaa07a408d41f382163eec0418f4102aa1f64438892682ab04d40024083800a034c06c80d501ae1b3c74086a30f4a44e40418ef7026b498408dc3a91e55020e002837f026208bc95e4003800a1bf437c86ff01a6042c7dd80d901ae03446788fb300063a040418f41021a1d146eb8fa905f2046c7de815503e607dc7958ef70a5e3edc12c86a30f4a213c75b8fb9026a0a5212cc18103aa3ae20aacdd70076024c00280d301de3b9c50082512759046e7d980d101b2035c0418f410e8a3ea417c80031d0204346eb803b00c6024c00280d301de146c28f8fb71dee07dc0b387c71dce05cc42c8a011d723adc128812b12923ee2041cfb301a603bc10981ed0106375c08780531f52102417c811b1f7a146c28f8fb71dee059c0b7949a8237020c6eb810f1f520fb417c81ed00063a04049800501a6042c7dd80d501a2172c08d816f02fe05e475c8ef70a5e498c7db834b00d2104c57e411b812626641c0408383da000c74080d302163eec01d80cb1f7a172c2d987ab0fe63722001c0d302163eec07781050212041c6eb8fa91e820fb40f680cb1f7a020c00181548197146c1948fb68107172c0c191710b6500160858fbb02363a040658fb5000a12842488fb8800b046c74082751f7a10a46eb81071e82060c0858fbb0b9647bc0658fb502363a040838f410852375c041810b1f760344678803d007e3ae47bb80051f8209647db832b1dee14c42948b8284b3032c2b44005800a002400182751f7a10a46eb811b1d02041c7a0818302163eec2e581091f52020c06982fb10f21cc44358ef722aa14bc2258fb682ab018c594837c819709d47de84291bae046c74081071e82060c0858fbb0b9604247d4808301a60b945a187ab0f5e1fcc43888791f820964065822307d60fb47d9876912760d6208dc4291bae09d47de808302163eec0aa8fb5063216741b3811a863305547da80d101b2020c06b83191e821d147d484291bae09d47de80d302163eec35188ef0f4a1ebc16682d505a221244388f771f4e47f49928fc10cca19f492e8fb882ab034406c808301ae0c647a087451f5210a46eb80d30a2e0554477451781a2036404180d706323d043a284291bae09d47de810b1f7633c42ce81811d72049c298852f0a5210942f282951f6d0c662148dd7007609d47de80d30b661e9c3d983188857042c5e38fba88530414740810b1f7610ac7da84291f6e09d47de810d1e82172c04180d301de2f1c3db87bb0fe621c426880cb1eaa05e428ac52f1ded10ae2148fb701060364678842116ed10a60858fbb094604347a082751f7a034c5a7886b10d245543d9928107830414740831981de029a13ac08304ea3edc1e08e81085210ac7da810b1f7604347a0810f1f52034c18c8fc10e7621a43d98642863301a40858fbb094614547d980d301de0c644c585bb08df11bc2684515821a3d040878fa90126034c0858fbb01de0be40f687bc8633042c7dd84a300d2034c2af83191e5615dc3fc8fb88633011c0868f41021e3ea474a82f906323eca215c429021e3ea41e08e8102163eec13a8fb70946034c077842b1eee47a4919442b8852020c67880530a3a14543808629252910a61e08e8102163eec13a8fb70106034c06c80d501ae03442148f410bb61d1414a84d71f6a10ac3158fb90ae216e42af87f889af042c7dd80ef168e11be43591550e0d0a567d48f77052a46d4919442b884618ac3a844299bae042c1948fba8783042c7dd808304ea3edc0828dd7020e3d04194c51f06563bda190c62b14010b960828dd71f6e034c077804101021e940858fbb109e1c1a13ac51b0107042c7dd80d919e23efc04185c11f7a02d47db85210a2e10aa05ac0b51f7d055616682d505a23ddc7d3805f121d02d605a8fb901aa035c06c810b1f7617147a086cf1d02024c0868dd700c6044c7d484a501a6055416682d505a23ddc7d38519264a3f0433282fb083e37042c7927910dd055606a80d701b2042c7dd85c51e821b3c740810d1bae129406980ef23d2360205ac10b1f7617147a081131f52035406b80d90d9e3a040868dd7094a034c20d80b522b6360205ac10b1f76034c07780d7059a0b541688f771f4e4c9433285d88107042c7dd8fbf094a034c0418fb7016a3a0413a8f41021a044c6eb8fa90076045c7dc846f11220c846ec4117821a375c01d81131f5205540858fbb094a034c07784d11bb221a450087b31b020b34168811684eb024c034810b1f76034c358815502163eec25280d304ea375c0878fa905ea3e9c12c886b10d245543d982e51d6e3ee2172c0ef01ae19f49198f77264a0b34055427582163eec25280d301de09d443584d084eb01cc10980d302163eec8aa916f0d4605bc1fd817d1d72))))) (q (q (q (ReplayFast.packedGroup 6 0xac074806b1bae05cc75c80470842113c85184590c02259c4ef4047800a3ed400e806b1bae3bdc0b98eb902f6000c7a0802b03fa3cac09082011f66080c7df809b01b6011c0f380e91d0203dc04984cb19e63edc1c589911f72108c227862526564ffc33286531f4e19f47e092351daa0c1c3a98c01227a2fbc31a863106c215842b286ea80d700147da816f0002092a015c01d000a3ed40b78001005616741258dd68057026c0018f4102de33c40159273085900ae04d80031e82101c678874c803b000c7a081ff02de0004035816d24c6007475c802b0a463ef40c0912b1bad00ae74080031e8207fc0b7806b24c63ae4021809b02da007426580011f6e00ac7dc910922560e2a015c0031e8207fc0b78001165a07fc0b6802b061a0ff43908dbd11821c743bc815c80d73a040028fb50136027c75c804301ee024c26580031e8205bc0008cf10496375c03181811f7a148c28f8fb707163efc56c91091f72028421180a500d63ecc1c781fb05fe017c44c82d32799029639281e30756359a04fc0031e82026c0028fb51d0205bc0008cf1049602d4052809f01423e9c7dc8dd7007603dc26592e7278e1ed47e0915508f23edc1c58eb6816b375c01d84cb084610847dc8fb707164422052c05d00d60e3a04dc0051f6a05bc000824b1bae02947de81811d7218e4000816f000a3ed41258dd7014a3ef40c08eb908da026c22740a5800205bc0028fb50496132c0528ef7016a148c1c540b59d0200040b780051f6a092c6eb803b1f5202d47bb8a01246646d484240b5800a3ed402f862b04e637eca3040a5800205bc0028fb50496375c0018f4102e63ae40ea8f2b03e23a046eb803b099602947db838b0157128c04640a59bae018c7d4809308f21e2c7e08f7714023db204dcfa91d0218ac7bb8a0105e225e2046c0f723d2029a002c16f00020014234808f1bad001674080031e8205bc6788005011a01ac7e8408d80063d0402380f723d22f1a002c0051bae3ea4740808d0f6a21844358d8124661cec16682d11eee3f047d3824f0a320c541658fb90cca4972046cfa91bae024c0b7915522de1a7c500808d1d72016c0a48eb900c600cc09381291dee3cac0f8841f1f82214c3838fb6811b06040b98fbd1dee1c1c2918fb6800b05bc0024047894e12947e089231f7d000e0b780010006375c0238ef702e2475c75c40478006375c0b78001011a3eec023800104963ed4291917b04923edc9288f771f523a0416a8286811b000c6eb816f22f1011e7de817f010e3ae200ad2511d010016000808e8007084c039818307f63ef4291800300e6084c1fd8047132a011c039821303063ef4142817d1d720fec093816f000a409474040059e562b647db8fbf03de03e401d8127012a018c00089df000a3ed494c829f10a2455400a8fb8808f01cc10981831f7a0a1456c8fbf03de05f475c83fb01f205bc0ec8e811f6e00ec0238fb9000a43f2023c093040a049c031800113be00147da929910a2455400ac7b322b22f1c17989591f75000e1a48002800b049c4ef80730a465162001c0031d0201cc10981831f7a0a147df81ef02fa3ae41fd812701f205bc9328bc10a463edc56c811504da3cac7d9803b01263efc031829f25323ee48aa920322b23e9c1838ecf1f81000e039821303063ef41428fbf03de05f475c83fb024e03e4031800304160814795852315b23edc04a8fb300aa026c678801504b600dc2098005089645548ac82f9060e3ea495c8fc0802b3edc7d38dd32406004c8aa844b000b0e2c2499458800705bc1a484468003000474081091f52000c7df80471e82042c7dd85c5094a034c00285930fe900160008e81011a04247d4810500063efc0238f4103de042c7dd85c5000a03bc06a8221043a0fb40b78fb306fe111a000c0031f7e011c7a081ef02163eec2e284a501a603bc04984d110d2219c43687b30fe6088410e80a702de0004022803b002a3ddc6eb90ab1f520c8c055404780063efc06c80d501ae1b3c0898e811f52045c75c80b50fca02940238f2b03ea4882052c0b50f6a035406b80d90d9e3a040868dd7007603bc05240b5822e3ae406a80d701b21b3c740810d1bae000c7df80d322aa45bc351817303023bdc7de85231f6e02d475b810e822f035406b80d90d9e3a040868dd70076001437c86ff01a6042c7dd80d119e204ac08b811b04a21794209827704e2185431582cd1f6a4bac426843c8237035406b80d90d9e3a040868dd70076044c7d480d301de28047bb869f05aa474a08bc1131f52035406b80d90d9e3a040868dd701a6042c7dd805b00ba28047bb8fb50d3e0b548da92ea821f045c7dc408d82163eec0018fbf020e3d042e281091f5204146eb80d301de036477b83fb063a1fc43f687f522de2d144388b431f6e21e47da90750c923f02041c1a50119011e00286fd0df21bfc67882d10105000e0858fbb00063ed408780471bae43ac3d287ab109e44e43f987071f6e146c2978fbd1dee05549308fb31e5643d40fb8eb9023607547a0411b8b963722023c10f00063ed40858fbb01de041408680471d023d047db851b0a5e3ef477b85cb08561edc3f9831c821f043c0868f41008e3edc28d852f1f7a05e477b404780063ed40828e81008e042c7dd870710a21ecc1e0410f80063ed46eb810f09ae3eda087c51b0a5e) (q (ReplayFast.packedGroup 6 0x4e0448e81002a3d040048eb9003a004c7da804b01ee000c08680471bad03c600a8f4101123a0400e80f7005a1f443d9810a8113123c7dd80151e8203c47df85c5094a0404044923a81e303c47db851b01ed03c6004801503be048c078848f1f76004c7da845b094600547a0810101ee02840018001041203b4179851f1dee07ac0b34123891e3eec0098fb508b6128c00a8f4102023efc2e2846e81e3123c7dd80151e82040400184bf01e1047e850894481e33efc0f785c5043a02243f6401581e23a042478fbb00263ed407b800301121e948758dd703560052044c0131f6a03dc42791390e0e02247db4015802a03c607b80f102460072078cdd701e2002475c80131f6a012c001811f008f5164023411f80123ae40098fb50096047c07b4123835645e2009c0f70922004c74041218a0e3ef207bcfbd00123ae407b8e810a0e12447da411b80024bd207bc0d91f6a123400e40d99f7a00242838eb881373ef400481091d7102367bb82d51f521b4400e40898a3600b47df401d80123ae40448fbd021202247de8fbb00123ae40218001003a3ee4250808d08da026a055c52f03690076055801d0002026c0048eb90086000c02340ab81123ef47dd80091d72010c7db8461015502267dd80f700123ae4021808902423edc06c8fb52106526c7a081991dee046c4a240d989460362090c0f700123ae4021811f8a363efc016811ba7861f4206cc45b011902260048eb90086000c6eb80471f76375c07b838b0a363efc97387b50fa600b60048eb90006148c06c401380123ae40018013003a146c2918fbf1dee07e449b87d1213e1ecc3d586a31bae420c0904013823600b40098dd6805b3edc04480f70006002475c804301021ebc43883788027124474080f70112108c7db84a300123ae400080532256004c7de802d03223d046c191a7169d00b67db80a10012000c0008ef70a7a24140da84bf02ea0bcc0b3899303ee3cac7d9802d0aa1004e0048eb90006420c0cc8f411dee360c0f580130f6102262658fb700123ae4230838b1f7a1244841949b1d023d040cc8d8303663bda00ec001003a047c04d401d80023efc04492f50039022625e8001091a12447dd8e8101ee12940918ef725ea0222091c09300123ae40018001023a07e488c893705e61f4446d87b30243360c7a0401d9bae002475c803d00063cac24684911f76022474080f71dee0074053411f8a363ef4236811b891a3eea08bcef700123ae44a287d1022b1ecc6c1410d80123ae4247810b1d021ed43d9809301e61f4c08a8f2b021a148c08741158006498477b819922f104360048eb9021a147c087c9451ded04367db806900123ae400180011f7e2b640f787bf126e0bcc77b820512b1042e0048eb9091e360c74041098a0e3ed206ccebf1ded032e001820d04063bdc18e8f40816b06ac047400999e24da400440a5a0e6375a04dd2f51bad02267dd8dd708da14ac1c5408383d60c7400987ec80d73f0417d8fa8808f1a8c07892c28027213c89c844b002645b200ed30724c100269aa804700123ed40018cf10aba42040d2818f1e82375c77b80f90082020c04087a50f5e44e4438926100d63cac7dd81d925423a047d4801d11dd020e02380091f6a33c405286cd1f7501ae0658da51f7d011e7de9423008e15c4509813b00d628640418513129a0d0c54c943c8107508c7de8ba3177901ae6789350808f508c552400980d6020c0358089016a3edc6eb80091f7604248f38ef7008e42047a040479bae000c2498e81091a3ee402384a9083603c44838cf30136114c31780d90f0207ac3d28449227221240a9815708ee048c09287130bfa1a5444e41098ab2277a06cc6630da20c8204dcdd701e200ec48b400980d602d47db800308c600247a080cb06563efc77b85c5031e299a004c003016a3edc07e846309460022035c0b51f6e000c7de80d91bae11940358fbb0946042407e8f410013002442c809a801302d47db80031d6e112c7dc8009092202049618e808213128c2328b4f10d645548b7844b001216ca035c00309261234740806b1f71036602e800120f9022605a8fb7000633c409681270252191477b8f2b03e20d3493087d10fb21f4c84f87b310e21fc406c8fbd0c0a14f4400853b0b0e1c5c2898a13129a04246eb80891e822d3c7dd84931d021d740799057043504263d5800308ca37443518fbb09263a0206cc1271dee04a4795800324c21f443d98645016a3edc06c855d210206947a08dd701f20cac7dd849325ce3a0206cccf10e2e18944b340d3a8ae29b205ac05d175248c2052c00108d21afc6eb409f85aa1f2204dc7af0d46076c740406b88ca011e20d84a912661a8a015c6cb1f51007616682d516fa3dda001c0031f76001667886cc800700747db84a300d2001426580031e8205bc0008cf103b6075c75c8f2b023e00ac6eb838b01fa05cc0c0803d1dee3ef40ff8047047a026c0358fb5082a147c7df92771f66112c04a885122aa1f8c8ac889503860bcc7e085670d9e13047dc409b83ea147c7df406b9bae03f404a8cf124ee4b6c7d98fa91ba60be47d3929f140218ac36f4047800a000c7a081db1d7200ac6eb81811f7a33c4939402ba26e001200ec00502de494400280031e8200740ed8eb8803b375c0b981810a563bda002c16f19e200147da801d1dee) (ReplayFast.packedGroup 6 0x23ac52887c3016643cc0ad8499149a108c382843f0c4a2ab4245401d810202245298011149a196c00e8a4f14861ddc51183a10506000417e840a803b02245298011149a196c5278a43073e00c435387610ffa0bac51182830039022652189150cbe293c3898081148e19845118afb149a0a0c2fa80010736022434886a70c7a01342e388ac8113242c6bd89ab09ba0f5a040c6c50102290c044865f1af6293c5118afb050600041fb839a811302045218a530022293432d8a231ac20e84527808385060002040c6c5063e1ddc04080831aca523c5298a450772095c31940838d8a0f7c6bd408187ca1c7c48a84e1142a35fc0768113176901ae1dc83bd1c36290a023c5bb057d010e1f290cf07ce298a01ec7570ce200b61dc8f0680571984526401589d613b2009cfe514d100267038e10800b28f452682651459000e2da8b128003011c6eb801d00263ee404c80091d72000c0008fb5000a3efc255801508d611a47de8fbb0a463bdc08e81f900561b4488c80fb1f5100560028fbf00023ed40048eb9008e375c00e800319e20054016909f0f5643ac59f80431f750056000809a800b00047da801d00123ae428d81208003011c6eb80051f7603f40098fb9003a11e47e084ad0842002475c803d002a3d04001800100d63ef423680810f5e21c439d84d11f5217047df82030a5e130c5c381b70ece4c0c069406b808e375c7dd80fd00263ee40048eb900c6007400a8f410132000c000851b0a463efc77b802d023a07e43e98f85112a0bcc17d8fb31f520ff451c833e808f046c0048eb91f6a048400a8f41000202d200ec0050039010e07d92a11f51007604480151e8200747408fbb008601ac07e804680d7004c7dc8fb71d6e21643d780151e820074740804300123ae40018b3f008f460c6eb404380123ae477b811d00263ee47db841b095201a400a8f41013201ac3e8885f0f661c6423b8665008e3efc2b38f2b03ae3a0402180a701ea02b43c68fa9059a08fc15a8f591f4d011e77b806b0fa21ecc023808d01063caa046c0151e82002475c809d03ae248c7408fa9008603d4053408380064eaa023cfb700263ee420d84a91dee020c229806b0fa2217c23b85fd0e32011c0048eb9023a01a404c800119e63f0431a8667229a3ddc024878d048a02342b18f2a811b01a40098fb90132002475c811d083601243c680091d7201243e587b3002a3d0400181d702863a0413180ac80d7004c7dc8fb71dee106c254804700123ae408e80690132000c000840524c243d47df8f2b1f6645347bb804900d611dc430878f0486149a035c001013a173c009806a8107002475c811d00263ee420d84a900060004428885510be427c23b840524c243d47df8f2b1f6602742e7806b8756515a023cef71f6e004c7dc80091d72000c6eb803d00d6011c75b406b800a0e2a023c85510b2427c3d787a9126d005600280151f76171408080131f7212ac0f7800309aa281410e402b8da21b0c03540158426004c7dc80091d723efc00a8fbd005612a42568fb71f82020c0238dd7007a16cc3d291390a5e043a023c2131f7e00540098fb9005612a47db84a11f760024023809a81073ef4004800108a2375c429852f004206d489540478156488a015c0151f7a3efc109808d1f8200ac2288dd7008e3eec00e80f71d01011e0468fc1002a3ef401584511bae011c8398fb4808f02347e080151f7a00ac2288dd71f7e11747db8d7d1d0214bc08b402b811a3f040238fb303da00547de8fbf00263ee404c80091d7200040418dd7007a03e42d9810b0f560bfc3f980170056032c74085cb1f76141c2498fb4810702347e080471f66029407980d905f23ea436880091f7e02347e08001008e3ecc05280f301b20bfc00b820d1dee00547de821300063eec00e85cb1d02020c07840f39f7e01a47db80650a29029608080ff014903660468fc1008e3ecc00a8fbd03da004c7dc809911321fb400192151eaa02967d486cb1f7500ae0f68003003a4854015408d808e3ecc0f680151f7a004c7dc809900123ae418380d91f6a0424740804301e6007404680a50217018c085408d80123ae40848e8101e6011c7d9830703da00547de8fbf00263ee404c808d1bae018c23291591f6e195428a408d82123a0400e80091d7203cc06c8fb5008e3ecc18381ed002a3efc10980131f7202640008053225606d42978fb700d21efc3d9924f011a37ba084c0d91f6a00547de8fbf0426042408f8dd701ee043208fc46d021904260238fb3060e07b400a8fbd00263ee404c80091d7204246eb8063007a03e4085d1070b65042606c8fb5008e3ecc18380151f7a3efc109800902123edc034810b021b124c7dd410b83da004c7dc8099000649fa084c52f0b45036600a80d8808f00547de80091d72042402380a51f7e083c000804709721ce47d380151f7a004c7dc809900123ae400180f9021611942288fb71f8214bc1808b3d1ded042e0048eb9007a3efc1078001008e12e439c8fa7002a3ef42d987a70f66124c740859b0da23ea2023c0151f7a002475c80031f76172c0238b891bad011e00e804681ef3ef4004846101e349440558fb6802b3efc28d8015000a022600e80470715012e6d08b291039011e6be8e80802b3efc28d8fb700263ee40048eb90a3e3adc08f8ef6802703dc00980f104a5))) (q (ReplayFast.packedGroup 6 0x4d4437980eb0b0e02b45f889b11c660f341e7826e81d7235482c8b3721de27fc1dc8e9317cd02ae9b480ad17e1015e07889bd0ae20fac9aa8bfd0062095416180f501562a0c9b6917d01ae03ac35583330102296c16085dd00ae1bec37a860f0aa6074c0978c2a81570fac078935517fa00c459b8b97077a1bf4055932e81eb15c41f580f380624da416186f309fe2a0a078c0f101e62f0a078c7850db2038c5af8a6917fa03c43a38fe481e74d541a48bfd01ea27cc07940f5966e2ff4384872b01e6235c46a83b911024164a5281bd01ea1e0c5f880f7166e3b042c080fd80ee2f9a07bcbfb166e1d1c03b8be7139215bc3338df081eb03cc1dc94a5037a2cdc384872b11ae2204078874701ea01dc5f8860d17cd03c659b8ec10e9a03c415f40f5966e1c241a489bd1d824da474980f516be1bbc5f388ed0f3203cc737869104262a741ff8a6881eb2cdc1a487090e560ee474980f513fe2f9a07ac3b9166e0d247498be70b0e1c243c1874d0de22d7c7378a690aae3e22079cb371ece02b45828bf081e302a42c440ad8b0e4d1c4e4408592d6186a03ec07d005a03cc5bc808502de2a9c0568b4900320e845b9865b16ea0a0c07a40ad810a05bc01680ad16e60d1403b804d01e22d9a056c4c90059021652580f316f200b405680f70032021207bc07d0db200b2056ca4b015a03cc5bc802d0e6e006207ac14f05fa0002079c70326a200b2078cb5d057e150c23d404390ea220400a402d80fa00b45ba82550085021632d8b728087010c5bc804d16ba2ea44c38b73057e2c2a021c02d0cbe2dd2016c62f16aa010c5bd935516f21f6c46a9059005a2d24779869100fa00c43f5801116e500b60168085009a1a2c056cba916e50216317935500862de43ed88e1108e2dec5aa807d010a23b41f78691063e0b0c03e82c11d5a2762016c62f26aa010c5bc87db11c2211c46b88b316f62d54016804d010a23b4348807d06921fac5b9888d1f8500b62fe86930ce200b447640859c8201f2021c77516f21c2c39588d711421ddc03e896f17521d3405e8b7301520bc42fa801104c20f9438f861f0fba10cc02686a70dee06e402183e708fe1c5203ec0f316ea06140428b7915d619845b98b5d11c61a3c078807d0d0e1a0418a86910d4e1b0c5bd80ad0e1e18ec22280e301f901f60428b790cc22dcc0798b7515d62a9c6b188a91012238c5ae81850c1e03d41cc801d00fa0abc14180e3169103d6078808516f219845b980f316ea2bac5538d631152206c404868f04e6238c5ae818516aa0c9416d82ad05620acc3b880f70d0903c60428b790cc22dcc0798b7515d62a9c6b188a9101209cc4718b5d030a3aa407a8b5501fa03c4192867916920ab4158891d00fa0e5c52540f581e602145bc8661154e2d745b98b7515d6040407a88048203040418f80f3010a2de47548aeb0cc209cc4718aa716ea061413e828316920e541cc891d1402494433e82e11cf904060428b790cc22dcc0798b7515d62a9c6b188a91012238c5ae82b101eb01f407a40fd810a2de43308b7301e62dd45758aa71ac622a440d88090d1e09cc4718b5d030a2d5419282db055a0ac4159868301ef1b0c3628b0111e503d61cc8a4a81e7021432f8b7881e32bac55383250c2a2bac55388e3107e358a056cb490c2a18bc5758aa711c609cc150863f015a0a0c22d8f7c810b03c40428b750e162bac079868f0d1a2dcc02686a71226180c5be8b670c5a261c2198f5281e70afc0428b750e1603cc07a8a75009903d65be89870bc610cc37040f396e6238c0d740f195d61c9c079808516ea0dac0788b7281e71a3c1b58b72810b196c5b9801115ee196c4718aa715d62dcc347872716f61c248c6895311ae013440a8fe1010a0acc8358b5481e3238c7e1408596f23ffc5bd8b73010a0afc760408592de1a3c3458aeb009a0aec2bc8b7b16ba2d9c8c6879f156d0206199832c80d71d34377822c808f209c4dd403d84d228c2015c0771335007600e803d008e00aa01eca5306d600f45264047810200f6393803d0e4e011c042806a808f011c035c01d14a9011e39380cb00d500f60788a55007a293c35691f9008e235c12b872e808f011c281804c808f011c8fc8a4a81e3294c38480890872291a01ec04d0bee1a2c529897d1ed6235c46a88b320b2007452a8693007902160788a5280d7294c522806b122a02144768f6714921a442c5932f14961bbc9b440f1a31a235c39e8a350fbe01dc2c18a4881970d1400c40ad8a4a22ac7b940ab8d2223b203bc0770f0602ac5d74077815602b403b80ca81b32b8c54f8a8f04d62ad2069c82915be2cd41328b80800b120c00240af8e9a1bcc1d74077890a28fc03b82810d0a074c0e886ab048e294405740cb839e2dac20c40ad8196121405580ad0e9a1bcc71a82c500522f742d740ad8aee00a2055c0ad0156032e3a686f1087502ae3a580ad0eee1e0c60d80bd015502b6056847d0aee02845d480bd038a080c38a9383016b0a448e540ada89e02142e840ab95661264146832d14a10296176809d8756078204dd2511541023615e83cd076502264b9804c81034d54529401da6aa0072017c3e50119007600e8915010200bc3568a4f0d22294c3858088811b23ac528402f87ca1ddc36a802f291d0226529801d0e56235c38f891501020f940dc804d0d2e) (q (ReplayFast.packedGroup 6 0x236393936b021a0daa007c00d001e4dac4d28969011a00c44c180c312ae03141c889ae8187024c04b80c2818b00343a7800f01e602364b4800f26d626943c1800d0122023406289af0fc2255c3a68acf0dde02a43548857265202c44ed40c582720236007936b134a16ec0068095013226a447888b511722364443918d262e054a007c08d175226940078968811b02344d480a517522692052c7dd270a23c2046c9a1001a02344d28011029e255c1a481390c0e4ca44d7899d077239fa046c969001a268439385451e52260c09c836a801f09a449e400d812a02649aa800d102621fc03b931713c100369aa808d12c6003c00689ad01264dac503945f129502369aa800f0126025c05e8ba9140e02344f089d7110a22dc4788a1b058631dc9b4408d817a02440e790c3038a232c344822b08fa087a007d355014a286c4fa807713c202344b1800f132e024c04b8349018a287c2c582c31c362e8405e8e8a814b4d544fa807713c216043a089d7110e23a434580a4818b4d54007899713ea01dc4f085810e8202344b189d7110e23a429b8a1b0d163cf4503408da6aa25fc9aa89f50c32278400689ad059a003c4cb80950132024c04b81850272287c4a58da9064a09945a9400fa6aa25fc9aa89f5011a258c15f93550132025c0078a1b1bea02965d48a06801f4d5400689ad0c0e27840078a1f0eee13bc3a6408d859a06149aa80950132057c4f0815b104a21fc98b400f877a025404c8da923163252006c00d01c60234007800d04721e1c1e783cd26320ce437980a504de02c42f7863712150236046894a8187189c58e8816811b258c0068b8d140e003c3c38267012a025c3a6827319b20eac65d400f92fe003411c8eff001a26c418f82390f0e024404a80990126025c4b1894b04ca0b6406388130dd20d0443f83b1075e3a4c0e3830913c20fa430b8572801b024404a8099011a4d544f0815512564c5c44190c7001a267c4bf899704621fdc4a58ed912c60cdc19886e2801b4d544bf8099012a0234070935513c24c5c44388ff143e05740aa892b076e265c3888755192a0ee444184eb086e08c40b38eff0126025404c9317110a2064007800d012e258c0c28627018619942ff88bc8187031406180951e6e01d20b3c08d26aa025404c89e1262e287c0aa892b076e265c44184eb086e17d41b58a0682bb0234070935513c2161c2c58faf143d056e76c894a82ab0384046935513c225fc09f85471b0d03869aa89f4811b2db40708095013206140e7808d0fde4d441f986f319822f7425f894682a726744d781bf1341053e15f814f0d1e402c03e8ec10a8a37ac3a08ddf16da2dc20a7d00b057e053a09ac495093a02e409a414f829e1a3c6f5873f009a04e4008414f8a8a402c03e41498aba2ef46924143a3920bc209ac0a112d904c612e8184825f0e8417340038d761c7449f80030d7a16da096c01913ed04ae114840e8253324c3a64125849a216a091c44300b20bc2033c0671efd048619c8272823f0aac04f411b8fba013208bc65113f1043e6fb813b00c20984843408384d20d6c103851110590026041811b021e29b408b8013023e178ca4d8008823f046c08b801322f600261b5811f02360e94537801514be045c009810f14da1a9c4bb865b219e4d9ca088a6b07723aa400080090e160aa43ce411f8106046c0878a6d022e004c15d836a8107005408d81170026043c5368a570742196c175808314d5046e08d8117822e4d545374117823e045c00e411f8c2a15c4538810f14da246c8c688d71142209c00e87e11d1e28dc1aa8a5705861b9c1a0917d0b7e187c5288a8a82371984009410fa6aa043c00e411784d20052087ca6f021e2ea40128571002629c43458e16821f2a945378013226a0056085801513fa0afa085ca31002a1d1c00e8ba9145a043c51785f70c160984002810b14661c248c6897311ae10cc459835e8217005415f85830215043e00a8583057e4dd4514410d8b5a061200ac10d144e4d545188ba9145a0044087872f11c2211c46b888110ea00748058a21002a37e45078a28821f4d54518810f145601e49b4410f8a8204349aa8a31175228b400e900b14420e9436b868b145e28ac9b489b31e0a324c0ea88fc821b04345d48a2d13d6032c518410d975228b40138ba9145a28bc2fb873f077d042e0df8a288213160c969400b8d6e002a037c53f0ab900fe01f806e82032ea42c440fd8f0e068207bc54d14fd03d67fa866a81e34d5402b40eb84923c8404740e38aaa533c5a640aba6d6004a02bc057158202ac2ad8ac881572b1c0558ba9002602f43848057158230c42198973158a02b651d86628157015c5608ac715264dac00987e11545015e2dd8aa3158e2b0415f85451d1a1cbc09d88d710ea2204552801320162a4c00a80bd26fe2afa009c057002627ac5e14057966e2ff47698b5f01562e5c02b88208157004c5e180f500ae0d1454e80e280272cdc0558b97069201dc0098be726aa2ff44ff918c8027161c07a807713922fc478285550aae2d7c0098bfc815703d402b89bd015a03ac2c380f1153a02ac26986ef045608dc29940f58b0603f2078cb37077a015c5888025164e2b0a056cbf1015a03ae59b80571622402456140e3966e00940718e1717f9015e02b8bc301d627ac5fe40eb80ae2f0c19c8b37231a) (ReplayFast.packedGroup 6 0xef45b1834312be015a042cba900262c540138ba900262d8c1358b9906861e143478571180e01dc5f680f11e1e20ac4128b91114a206443f86a51fae029423986d10c3a1b94a31918517ed01ae0598ffb03c1005e1a789108007000c00b871d09c61ddc353876b0dee083c95880850e9a06e403580b30dde044c04e8ea08007000c1ef88350b31000e0018727074a1ca2042cae10722005e0188003802e02140014071823a046a00bc08d00071dec5d680f5002e061403887270ef61d3483090bf0dda412c1c280030742035c11a80b303ca069c15b83d11e8602bc1ff87f70a7619f435a85b124e2125200bc0f500e200643bd83d10bce084c1188235025a357438e876f0b0e005c15f836f13ce203ca3040f58e4e01c407e80f523f103f611c94330ef60f641a3812a81eb1dec11c817128660a4c71985ab0ed21d8c076812f016603f2038c0711aca0f543bd944901e9048e3a8812282e30c3c47241698ef61db44d583d681e707e4079416180ee00ac01494850e3a193a062c26b0189032e1e4883d0195019e04180670e5e46340b48abb02da05c427384df22a203b42d4816082e31cbc041918d00ce2aec2a08783046617c20b6c34907b60a6473241698e561c2c397918d0a923002033c0830e5e463459d400d801a019a025c00d009500fe006803e811700340454167801a44820afc00d07f105760068b28803f003400f4039801a00e20adc00d0e8505560068fac82a700341b1411b801a1cc208ac00d15dd04360068dca8217003470940f3801a4462067c00d019d038e006889881c300348ac40cb801a4622063c00d0f1d02b600691008113022406386150e4e02b448f4089818e032c30a857101c22d94026918d0e12235c0448433123e22cc2fb868b06bd0386063826901e1031e065816f0c2a15c40638b6509fa0384396807716b5038630a857116ca463446b88a109fa009409d806115ce1a3c31185091bd5031e065878302de03848c688d7018e1d341a28d3281c305bc30a8571157604fc75140cb8606098430a80cb147609ca065c16f0c2a15c406388d7231a2aec39740c79142046c09f8f1e818b1a3c1b940c19606408458c4091808e020e5d48570808f2fbc0608ad30106308c39788d71142031460c8047174a2dc41348f1f06ea1f7409d8b231842032c70d8bcf077202448294047818a3064569808318460304397804711ad0316041836a818704fc13f40c18106152461140838cc2020c60c4047808e2dc2041cb7115a609a406080830e8e0afc270850d14f210c43108bee81832dc413486151846401c89a8fe50d1e29e459180bd17de26dc2a48c111d861ba4597408395a61df45f78439010604fc53c80c106e22e92060cad3137620ac452865f1072307204cc803022a1e9a01ec4b915a9003e007803d030a2ea404c8a65018211cc19c80bd2706126c0a18e7a81830304159803d151200740858ba9150a37fc13488b51146380c53740c1818202642648a648183030404c8a65272a0e8435083391b22276417681d72165030601e8185001f003c04c8b8d14c9003e04c8a65007a003c70680271509003e04c8a6516fa08e4007403d807a0264532801d0216030c52085ad00ee0d144f28a5d057e03043478ba91509030e12a8b90807b02645328345007902963478b911fc21a9415987a3121500f601e809914ca4dac47b80a4807b4dac542803d0039029698c82730742337204cc09915122ea4542807714ee1d040618a810b022e5405240c3814a026403b84e1017a254451c40a58132029455e8a84814b009c04cc07714ee0fac5d48a8501320b0c5be8a4115b61a3c0528a8d01860d240628d3326d1031603b8a770e8200741f58a810b02085439a874911d204ec41788870f263dea061c3eb14ba0e8c38883bd19ba25d49b48a80814b04e46d183a319b902667f08b90812f2ea4a30914f01522e6a04ac04312b6224c9a6400f817a30e2006c00d001e235c395870b0ce6196c2b8800d001e235c07987d51395024e0e5806c8123084c9c8400f801e0244161818728c1003e5d480c5102a003c0498097012a189ca2f8934812b026404a8881262e25745b68091814a003400783eb0062025404c80c311e222d445c88d9110e4634395872f018e024498b854d033e097c49740c78132025c15f8df48187003406389f101c21cbc06188d681c3151400640c7801a030c46b918d01222872061c881012a026403b80e0814b003405280c3141a3854062c0950132220403b80c481871e5400640a59e7a030c33980a511ae22cc006800f07d600c404c8097140617f41ef89fb0ced030e006800f07d62bdc01840a5801a003c1f580310e561c2c57b8672812300343978541012213da007c00d0186038c007815b0219003e006815502a6030c0078019014a46340638a1c82ab003c00680cb01c6030c0068155231a28320aac5ad001d054e071800d001e054c061800f001a46340ad8155018e26020adc00d01864634071800f141a031e2c680c682ab0984134826b001a030c8c6800f129e12ec49840e38186038c00640f3801a1c2407941538032030c086c98d0e1a03ce395800c81c7196c063cf6b0ce5030e00780c300ee235c4598881001a025404c80c711e2032c070d31713b9031e04a8099018b4c5c4e840c381862b9400640c3801a)))) (q (q (ReplayFast.packedGroup 6 0x31a425280d90e0a1d2c381855d0c8a16ec2f7917f09aa230c62e886718a607ec006403981d602dc002874b0daa1c1437687030de2018c1e980f501560404004846308d203f432284790a6a02546a28d0f0aba45fc25285bb1a5a00e426a4109800a07ec08680e105f233ba080cd4f0a4635040048d51095e348c0028d1307a61c143a5870308be157469b85ef0c8a230c8bf8cfb1a5e0aa417b81fb163e184a055c0050e961b5407580f5016e04046a78523033602aa080c009000a1d2c36a80eb01ea02dc37686f108d203f423c85350336025207ecd390a4603c207accb31282002423c8469195d00e643382f9007103c669a8d3708c6317a075c14b000a1d2c36a87050e0625043248662816f1bb43788541016e052c29c40d9800a03aa05bc00501b202dc075c3d30206315a06cccb301b201e464d40d9824e03ac4ef80d881d7063469140d9a04a127205bc74b0a8217a438180b718d2312c06c886d0fe603ac03c8c49177a03be002818d03121042075cc4b18b247040c9818d189e31240f7830481b3170425284d4816f11b400440b1816202dc62882a919ad02de15587328163001462b8cdb054e33ba02dc0050e0a093402d40afa1923392055c095001102a6381844c814f00146878d2d199a3fb463f40a5800a315c2358d0c800f323c24f8006810b00242a490bc80b72764139404580be00143828273260a124c0a140199a3a124c63d401580b60ae2002c00500ae1bbc0428045003200540b5805708ae1b4433d8594810b1b1476a4015800a006402280570dda1bcc1c683f72059001602b8651000a00540b780570de2125c4a080450e065124422855c80e702bc656401580320114382837b002a048466e401580320dec002816f008a015c3258d650e06098419c8149010a0d4a002c01904fa011418f87050e0601cc0b28005002901ce00c80450e0a01cc05280a9014e3162054d2f71afa2d82052c01904fa011418f8703002a0e4c66e907f18b101ce3798045003202ac13e831f0e0601cc0528015072606c48d48cdc802b003c00a880700cd02963798045003202ac05280a8815710041fe9372815300640228705014e3322052c019008a1c140528cad014f0e4c002c3390009029602b86511282161c3788497003201143258d6506ba0fac38286f30e0607ac0ab87d30fe2088c2dd83390aba2a6c0698e851fb9006602280570c5e0c7c38286ef0e0602a419a833d04e6412c17786c50da2002405283f708020e8489380a71daa115c07680ab016e2a6c00c854901a61c143818a9b231a235c0e4882710ea220405840b799863fbc6538cdf19d6335c253887281631c1406c88e3044a1c145668b691db22c6a053c04507ee1bcc7a783ae814b015c00486d10d8a412c38280a904e61bbc376870319ba34a46918a9b0a92349405286591a3e1b042318c58814b011438280a904e6337419e82ef01a6015c22b851b1a4e1d4c26d8d1a808b011405489cd0e060e74382827319ba2a6c0a680d90006164406983bd1a3501164e686ed0de61c0c022830d06160e22022c35d0e0a02a45e68f57237e09cc866833f0fd2484407780a502de05940588c4718a2313c625804503d646c405340b181523d5c86687e9179a4844052816501620024382827306ba0c7c38180b71986333c54d814d08da000c45380d2816f00243828273237e3d5c05b8ce518e6329c236876519ce1f440d387b31b06323205bc6f100123d5c3f48bcd0e0a1bb43818a9b0a92250c0a381a71a9e14ec23492311a7102c600487051a46316423484631a3a347c2108aa8814b1c141398703074a47046998cc9029a029400240af98b205dc66440ab8e06058c0b583a11021021e04385231b4d02960bb8183042e32b469288e30a3e39a204ec4ad0989025e02e92308127024c00440959a46024e2318d1e810b1c141bd83830a3e33746948d1b1a4e1d4c06940578e0a1c0c33140258b160252004d3550011004e05880b71c360d244ed936d01262172004c057010a004c0558615001225f2009c025154a004a012c08500ae00944be806711b20afc46484710d162fd44be804d00ce235c43a8827114202f4746809d165d02165d4801300ae004402b8ba9010a002400d808d012d0276280810e812f015c03388df112e235c44088750ae22c5c41b8b0f175e2c34044c4eb0b16173432e40098026022433a8008810b019c46b80130ae21a3c1ba8b651d8201dc4dc4057938e015c04283cb1ea2071c04b89b1066a16541f485a4812f02143c2805707960b74075807717da2fdc2e98aed12d63bfc60382130efe2b2a042c08526d6004c5b18097162a09ac347878300ee2fb4012809d0b0e160c39a877f0466461a04ec08526d6004c5b18097162a09ac347807717da00942c180750e6a06f409d85750efd025e042936901520402042c07717da2fdc2c0805716c60d240128085162a061409c8c0706d6162c009868f04d623a4a2a88870dd21b744628be112e902164e38085011b0b0c04b408580ee2fb45fb858100ae2f145b189c7004a300c5d485710026301c345858b11d2221c0428473084e02f41dc8081125a2ac2042c07702122fb202bcb631752004c078826917320d0c02b8571180e1c4403b8bed004a13ac5c88255180617dc3cb889f0fb9015e5cc8ba90ae2301c58a8085178a) (q (ReplayFast.packedGroup 6 0x19446418cfd093e02d4673402f801a00540048469003e146c2978cb50d86355c17d84e501f61c143818d4b082e198c256800d098618bc328886319fa19b46a98d070f8234c200cc6c30031007e006851b1a9d0056004800d000a1c0c00f8015005e11a422f8d411a1e175c361855d1a8e147c17d8cb10072338c15587cd18fe123c69f8d1f095a02a40568ccc8073117c00a870504e6249468f402f80120054382801b001a001438180f11a1a34d42eb84e501f61b0c2ae8d3d0a3e05bc17d84b1195e264c65f803d005e0aac1548ce119ea0c4402d402f995e001468686c31a7a0bec0178ce1015a1f3466581d718f900be65786c302de139400684b9005e31f405e92c8805f00146868d3d05f61bcc05184c5093607dc3c483e31a55007e00680050e0a1c0c00f8d431a1e00bc2eb84930aba31fc0b780390f920b3416a827919c500e60028d0f05560114671402f800a343c07d8705003600343a587030daa3504017855d0a3e05bc6588039093234fc02c84a1088600d49158cf70552377408a8d2d03d6173c0838ccc80733504002874b0daa343c004800d0e0a108c24880930ea2424401c402f800a1d2c36a8d0f0e0a006c004800d0bb600bc69f842309221d4401cc119015e173c15580a6805f00342ed8ccd0b763504002874b0daa343c07d87050036018c23984a12112133443488670826217c0ae847508ee34b42af866506ca173a00fc7050036002400680050e96118c00f802f09c2176c8c28ccf007213346a48035082612a40208ce5007605dc28f8cb280831c14598403b999e001468983d300c6003415580e700961e943d68d2f1092208c2e7831b08ee497c3cd86650596341201ccccf000a344c00687050846124422787510232326c67285cf02fa0a8c697402f8e0a006c0048463003e003400287030aba147c0b7802f1a2632cc01c8d49084612443a88c81023e339201cc00908c60014689874b0daa05bc382801b08e612a424c80570c9600e467d81e7022900e600684c70d5e02cc076402f89ca0034381870500361bbc37686c3005e0a2c2db83171a0100be00684b90de601dc5ee85b8803f003400286ed0de2353c68a84e1091a124c07d8d4b190600ec00f853b1eba157c5798718803f1b0c00684b900331bb40b4802f1bc5003637686f1003e003429a401582b211ac2328d34801b0034270806f001a00e400f80730d86005400c84b700821c1438184548083002437687030de2116429c862f0ca201042358bbd00f2063464b404181f6018c3818d3919fa355c020815f1a620ddc1d0839d02de0fac197407380de007c01c800d000a1c1424990770842006c2278751024600fc63880851906327c3e6809905e62c94668406f803e002401c800d099600143828d1508ca029468784210f163fbc27081230109007e00a800d0e0602a400f849309c2263c0f2403f8ca202c200fc00d09c200e40068015003202a437687030de201bc2ae852302de069c00f8063000a331c6528c8b01f61b0c0fc893719aa1f4c17d84b301c1007e00a87030aba069c0b786f10dda01bc2918039001a006400280f903de007c6448c910d86328c17d84b3007e042c08a8c8d06ba045c647401f803207bc381855d02de005437886ed00de148c01c800d00c6001403988030f4a45bc89c893719561b0c00f8cb880e7005437886ed0e0601bc2918039000a1c140398cab0552198c3288ca880e71c0c2ae816f002a1bc4376806f0072001408e89450fa21f4c3d98d8300e631e424d82a9032e31d2039c03901f2006400680050e0a1c0c24780731a221b0c33184ab0ca203cc68c8cee80e700640f7803901f2018c3828703055201cc89280b080e71c148e2812519da33e425587fe8033005401c800d0dda1c0c3788019196e01cc6aa852309c201ba039c0051a2e002401c800d08d6119469d8d45092612dc3c58ecb190a33a4058809480331bb4378814b0a72052c0028d170e0a1c0c00c82a90cc633fc3288940803302a4669817703d6001468b86c31ab20bec07d80090e06006469d804108be056c0398d45095a0fac6a68ea9032e18bc67f928b117d00660028d1705f612342498d4d013a321200ac07f1992349c00a8039001a025c270800903de001468580fb00c61d2c3818149031e148c0b1904b0252347c22f8d1d091a00645288d211b060bcc9fe87b0812f002403f80390e0a1d2c3818d250bda11ac23281491a3a347c04b81ba80ff003401c801500fe001468584d91a4a002423584651a3a347c25b878b00323b2c66e8a01012b152c04f407f8e0601fc270814880ff0014208874b01de0654494812880e703ec03f40158dda1bc429c800d0072349c0028703195a342c0fc86c31a520bec259801502de46dc039401580c6001468580fb01c61e94067909f0e96039c49b811519ba04a400a800080cb0b545d540398dda1bc401c8539007231a400684e118961c0c2ae8c5902de07e4032800518ae02a40d38c4f189224dc3e986c318d6007e259801e807300343818039012a100c6334095800a315c38180791892049c81293cf188e0bc462882d50eb2002201ccc5903360634793400d8072316401c80eb189602dc633852318c201a46328c69094a0364381819b001a317c383915507420ddc1bd810918b9003605b803918ce03ac625819b18ca) (ReplayFast.packedGroup 6 0x23d446688e10b0e07bc259884715a203fc17d81670b164d1c002403b800205bc00180310076152401788d711aa237c4708875110220c444b803d17664da403b8ba70112001201ec88110ea000c332870d068638a4794836d009200f459a813d04c62db400289d509d619742c184351176031c16b87e510c23c2c92993170a5a15b201ece2906861c341b688471e2219bc1de88f504222b4425982fb03de03fc6cb80e080771524001802f11ae00b601886070079007600180270012152401d8b81004e00242a4803b003a009c004854900762d2c01380090a9200ec001802f11aa416401f8f111b1a084c10b858709a600b201fc0270012152401d8b56807b00142c180428077000c018803b007e0b3401e802f11c2211c46a883120b2235c4138a5912422ae45308d8d1eca143c56882f7054a022a01fc00300761c2439e802f11ae209c470884711aa416401f8a5912422ae451e8a611b1a3d941f788cd1c4e07bc16b8327064612cc7628166807f00c401ec003005e235c41380c31d5e2db4206403b80062ecc54b8a868073539400240338b02162c64a8df1138a25841e283c31e4a133c0aa80cf10ca1f9c9298da90ada199c2788476805f4d4c14b401f839e0012009c0012631001e009827a800b00049918005008e000c00f40058002009c019874f003e00bc018836b17922e744e993691812001460986a50c1200242a78f110426085c1ff8a72800b00043a7801f00720b341b5803326d23024003874f003e009c017836b00662f245ce800505120d0c1de85bd152e15146fc82111e2219bc47a813d043212cc0794039800200cc00f8027005e00c401c936900762ea45e489cf173a30241de800504aa304c14182890a8a022c47a403b807200cc00f8027005e00c43648b68807300cc3a7836b163500ce00f8011005f0004019802f0cca0d249b48161006b02f4040834922a22ac40e383dd076100ce000802f0cca1062017c001005e1064000834922a200bc00f874f26d20afc1b58033029e30242a28b691fca37e4539813b006a0ee41d785991dd60b2427a800b01721aca01ac001004e007c9b4814f1792019c4708847137d00ce3a7836b1636000400f93691632151401a83b9006500d600093690692454400f806711ae21d41d783b11dd62e4c0e581c714a204d4219850b09d21c941d680e50cfe02e424c40338002009c581936922a2007c38488ed1b3a1a4410980c10f8a0ffc09b806c805f00049b482bf1752007c03388d710ea209c450802f288602341a4804d02c20b7c087402f93a6023460a402780024d4200fc00101221d3c39e89e326d2303c1b58c17003e0234590868f16de09ac15f88e928aa21ec374841d0011007e048874f06d6305c4f180270e9e0dac01787d7003e017c02e8060805f009c05e8081006a00cc010859709ba29440e381c503c6242431c401f88861f5a00dc34913b60ebc1d882c7038e03b200cc00126d1005621c8008801b00043a6400795d2053c5b4400586860ef438683c706d2143c2e187a11d5500060008007003217246be801f22f10006004801b000e00e469180011a3e11748398d1c8003001c01c8d23022200bc004800d096e347492780051a163374003801b053a0004152824102de150400a87050dde1bb437987030de22a540438da7195a14e40ce81510822346c10787390d060ba46818031059e10e459940398012006c23084671a3e003468e402f80361504003874b0e062ef44868da68037001c00c8111000e023c6be907d009e006c00fc1a903c9006e00391ab1a49006600a80050e961b5200ac0071afa001c00a80190346006c0f240198032006e00a8b8b000d006604d8006802b1b0c00a8d1f08f219247548494802b348c004801508b6347200ac0070e0a014c22184231afa1262006c0070e0a4292003c00d000e0054004801908ca11b42708d40801b00540048019000e1384002874b0035001e00a8009003211942a0800d000a1bb43a586f1003e14ec003801b8daa11e488d4007802a002400c86ed0a821bc40068465003e14ec25c807908d6001400d8c971922124c83a878b1d9618bc0038c7080370054004801908d61c0c03c8705115e25347cc801a803f01e43818bbd0a5e32640c68d1e80330064270801500f2312462287050e060afc4a688af018a006e469801b017a001438280c88037001402a8e3a8033005400480050e961b54632846108ce318423c8c5e802b005462c801518ce0034381801b18c2002400c8c5f08b631942eb851f18961b0c63584b1000a315c17d855d02de02a40d38c4f00e2312200cc01518ce003400c851f1895006602b8705002a319c00d8c61003e006438d8c4700d2001462b800d0b0e1c143a5870318a20bc4058923315361ec4001864b01a631ac8c288f50e1212c415f88e302ba3c5a00fc62f0e0a001462b800d0e96124c02c84910daa31942218c63098e1abc32580d909422cc46298c5102a6079c0f586cf189d006638280150e36311c0028c5718a20bc43e682f705ea0bec6298c5518d61a943e74015801a001438280150986006400d8d151a72423421090750a5e320c2278751196a327c01f806519cd006e28d800c8033005400680050032146c68a4019802a0024234801f001a130c00287050036138428d8019005e3aa424787890c5e))) (q (ReplayFast.packedGroup 6 0x1c0168d8d11fe225c6cd8213042e003c3e2814500da00743528b90800f0004017808306d6001401d80310b16198c000818506d62df400580570036035427280511f45001600f8083000a028406880db01ba037c01180070026251a002c0110042001400b802b001a1bfc01983b1076a00dc189823a801b012c02640058002001437d86fd0dea00fa002c005004a0132002c011004200340008035000a285c2f0829b007a0ed402187b8807b430c02187390f2100d6008802100021bfc1da90b11c6a0b145c9861100060784248862c804300f40104011801a020c0008185006a00440248007009a131c40f40359dd60ed41d986fd2239004600081850056005c01a81e103be0a6c48c87b9006e0ed40088033024e05143e0820f009a003c082867f0082147403d80cc806b00d40038203247100d6000804b030900ae01a8045009900a623f80ed00d602cc0f081e3121229f2000c019000100860128004800f007c0274001801a1df400380470262020c3c28023017a02040298001005200ac1a887890042165c2ef81c480a7020c0068785004602f40408ba91562380407481c703c6071448482e280131c9400440518abe16e2002c57b0009013e2be8004809b15fc002404b890a0012024c48700090116244800480871204002403d8b3e001201ac4f9000900ce27d8004804b13cc002401da2960ffa003c01d0032001c5d481c528c20034a2183a90da6011200ec00707560712003c02704020094003859106660cec5d494430d2e03b2003c201004a0ccc19d915101da009c01e801d0692454416182471fc20b049b6885d000e1a1456b81cb0dea01b402884b5129212f44f48048803b00740258034804b010c01980190402009c012823d020e0bb41d394410089009600c8033288208041178025004e242446083490089012e0ba85f8808b02340008a3880872ea40214033975200cc021c31301020ba405d81d725a100ce100944114a10096a2083e10e3a1f0a00ec01d00ee001200ec019004a06140198083003a157c0298583009a01d40de804307725292021c0270096020c02784268067020c00e8043004e012c02283bd0e2225d2012c083003a006402185831752015470280248007000c019400f8006003a02bc0031535015600183ba80a7000c73b404f80064002025c00317bd01160018bb88087000c617403b80062caa01cc003161100c60018b40805f000c4b2402d80062bfa00ec003188500460e6800480130d24017400380061e541c380090cb60072004c349002200241618fe100210026008800b0c12452c32d80430e4600bc274802d001200e4005860922961c8c01780d7053200c44ed8af080730044352878309c2461457c803b2199002603388d7104e0044004807d11c6006c1ad813f01ae02cc09d86b314f500b600886092296001400180670cb600242c281dd17023f94543802d0d4a0ffa018c6090d720a6476a401180320614013803106920162004c039002200241a4801900b100e600c81850013004403388d710ea2db40028ab7001100b600e806711ae21d401692fb000a00242a4903f007100b60018231005a008c0b68908805b08c4001822f004600b201cc233007201f41098227045e08c403388e1108e059400182bf17a230a41a48df907e204ec1dc85a70b320ebc4d3902d000a06b434d89ff0b0e40c201cc213046608c403388e1108e237c44b835d00060afc2ea836f094a011401c8a0b17b60fd41f88103009500e6109823300ce237c44b82bf06de161c01c404b85f207ec065404584660afc109836f0b0e4d1c03388d710ea0014820800880734d1c4b080048067009c5ec800d0eee30ec00c80390066309c02a804500960afc1f888431082220482c8077006a4364002847311cd01160c28c2700aa00cc5b680051cea01141f888431082220482c875b21b21a4436d8f33203215aa022c03906921c940198c2707d628241098217150a04dc3e28057008a077c00b828e8097084c01983eb00ae071201ccc271762015401c8901042e2a1201ccbb102de00cc6138055118e240447c88fb0426209c440883316fe2704a1e93ab02763a9c01c4033877a2ec439283b9077a2ec41a483b1037a072c0e38edf000a0ebc0258eeb184e0154504860d00ea222402788470776014c1fa82c914a22a1410981350f8a00cc49c404b8096013e1de8bb10692013c02cc0010069015e6138bd9037a28240e781cb038e0154002805907de0c7c02b8b33017a02049c184410286252455840599086210444090591e32231202bc1c117b1014e2dd80f7004e2f6402b8c3b030a015402940578e3a1ddc1ab8b7e80ab16ec2c3934711a1014e5ec8217209a30ec44d884717b2085c1f8804f166646bc56e404f87720ef470d8bb080970704599404982660022000c00102c1011e0008504808b000407240438002307a020c00112cd00fe0009048807b00043af403b80024b6a019c001084900be0008700805b276c2cc401d8022009c004801d02de000c01d8b57005a00042a4802f11be225c5ed803116da00144b0936917a100b62a4802f11be225c46a905911ae220443a8b8f1c52050409e813b1e522f6c39e89a3042653940168005160e19742c18263086a22ec06380330fe202fa01dc16f000600ec4b88b4b17020ef42a48f6f1c4e) (q (ReplayFast.packedGroup 2 0x15c84c40078032009c0038001030a00bc00583db07ba2e447f08fd70c120eac01480088017001c1a4800101060dac001803b006200142c583b1037a234c00a902e800f001c000803b010600c4002858b007200b46c688f911fe21d444088970112172c4804007800200bc0c28083007600c4002858b0072) (ReplayFast.packedGroup 0 0x4d54041836b00320afc00287410002001c001868f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42148 : (runProg 6 (evenMask 217) (s42148,get4 s42148 0) p42148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h64 h78 h84 h90 h93 h100 h102 h106 h107 h116 h118 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,Z7711,(R u1 Z3 1)⟩,⟨(R u71 Z739 71),Z4678,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1649,(R Z5701 u100 100),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6838,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z163,Z3735,Z163,Z163⟩,⟨Z922,Z4887,Z922,Z922⟩,⟨(R u102 Z1902 102),Z6082,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6961 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z5221,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u42 Z2145 42),Z6446,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7241,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z561,(R Z4311 u90 90),Z561,Z561⟩,⟨Z1381,(R Z5407 u90 90),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z6742,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3303 126),(R Z7502 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3547,(R Z7750 u28 28),(R u65 Z23 65)⟩,⟨(R Z782 u14 14),(R Z4751 u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1689 65),Z5834,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2585 u58 58),Z6857,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3776,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5075 u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z6158,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2850 u56 56),Z7045,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4025,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1183,Z5290,Z1183,Z1183⟩,⟨(R u107 Z2223 107),(R Z6546 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7278,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z585,Z4443,Z585,Z585⟩,⟨(R (R Z1444 u84 84) u90 90),Z5484,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2430,Z6766,Z2430,Z2430⟩,⟨Z3339,Z7557,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z7814,(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4782,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1757 102),Z5868,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2640 116),Z6880,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,(R (R Z5131 u84 84) u100 100),Z1056,Z1056⟩,⟨(R u71 Z2019 71),Z6270,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7111,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u42 Z460 42),(R Z4162 u84 84),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1235,Z5312,Z1235,Z1235⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4495 u100 100),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1563,(R Z5591 u100 100),Z1563,Z1563⟩,⟨Z2459,Z6787,Z2459,Z2459⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z864,Z4832,Z864,Z864⟩,⟨Z1823,Z6002,Z1823,Z1823⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6898,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5188 u84 84),Z1103,Z1103⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6370,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R u57 Z2943 57),Z7164,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z525,Z4235,Z525,Z525⟩,⟨Z1353,(R (R Z5359 u90 90) u100 100),Z1353,Z1353⟩,⟨Z2299,Z6720,Z2299,Z2299⟩,⟨Z3247,Z7453,Z3247,Z3247⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4643,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u93 Z1594 93),Z5649,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2490,Z6813,Z2490,Z2490⟩,⟨Z3441,(R Z7633 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3515,Z7723,(R u1 Z7 1)⟩,⟨(R u71 Z746 71),Z4688,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1653 u94 94),Z5817,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2544 121),(R Z6842 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3741,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z935,Z4899,Z935,Z935⟩,⟨Z1914,Z6102,Z1914,Z1914⟩,⟨(R Z2771 u125 125),(R Z6972 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z3927 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u42 Z2154 42),Z6490,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z573,Z4342,Z573,Z573⟩,⟨Z1389,(R Z5413 u90 90),Z1389,Z1389⟩,⟨Z2403,Z6747,Z2403,Z2403⟩,⟨Z3317,Z7517,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3566,(R Z7755 u28 28),(R u65 Z27 65)⟩,⟨(R u78 Z787 78),(R Z4760 u84 84),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1698 65),Z5842,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6862,Z2596,Z2596⟩⟩,⟨⟨(R Z270 u38 38),Z3783,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z976,(R (R Z5082 u84 84) u90 90),Z976,Z976⟩,⟨(R u7 Z1990 7),Z6182,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2854 120),Z7050,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,Z5294,Z1203,Z1203⟩,⟨(R u107 Z2228 107),(R Z6566 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7300,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z589,Z4455,Z589,Z589⟩,⟨(R u93 Z1485 93),Z5490,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2434 107),Z6774,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7837,(R u1 Z43 1)⟩,⟨(R u1 Z825 1),(R Z4791 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,Z5958,Z1771,Z1771⟩,⟨(R u116 Z2645 116),Z6886,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3833,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1067 93),(R (R Z5137 u84 84) u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2024,(R Z6310 u28 28),Z2024,Z2024⟩,⟨(R u120 Z2913 120),(R Z7132 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4182 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5320 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u42 Z2256 42),Z6654,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7419,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4510 u100 100),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1579 u29 29),Z5626,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2469,Z6792,Z2469,Z2469⟩,⟨Z3412,Z7607,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,(R Z4843 u100 100),Z879,Z879⟩,⟨Z1831,Z6018,Z1831,Z1831⟩,⟨Z2725,Z6913,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5200 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2083,Z6390,Z2083,Z2083⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4263 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1363 u28 28),(R Z5391 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,⟨Z3257,Z7465,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z707 7),Z4654,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1604,(R Z5682 u100 100),Z1604,Z1604⟩,⟨(R Z2501 u110 110),Z6818,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3447,Z7669,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R Z7737 u28 28),(R u1 Z15 1)⟩,⟨Z754,Z4695,Z754,Z754⟩,⟨(R Z1658 u94 94),Z5822,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2551 121),(R Z6847 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,Z3757,Z194,Z194⟩,⟨Z943,(R Z5060 u84 84),Z943,Z943⟩,⟨(R u102 Z1957 102),Z6126,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z367 71),(R Z3979 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z5252 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R u42 Z2161 42) u58 58),Z6510,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨(R u57 Z3031 57),Z7260,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z577,Z4351,Z577,Z577⟩,⟨Z1393,Z5439,Z1393,Z1393⟩,⟨Z2415,Z6753,Z2415,Z2415⟩,⟨Z3322,(R Z7527 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z7769,(R u65 Z31 65)⟩,⟨(R u78 Z796 78),(R Z4766 u84 84),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1704 65),Z5849,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2625,Z6866,Z2625,Z2625⟩⟩,⟨⟨(R u78 Z287 78),Z3801,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5089 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6206,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2859 120),Z7075,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4123 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5299,Z1210,Z1210⟩,⟨(R u107 Z2234 107),Z6586,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u116 Z3105 116),Z7370,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z593,(R Z4482 u100 100),Z593,Z593⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5497,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u107 Z2439 107),Z6779,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3372,Z7584,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),(R Z4795 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1790 u43 43),Z5974,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2649 116),Z6890,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3840,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R Z5170 u84 84),Z1079,Z1079⟩,⟨(R Z2052 u38 38),Z6334,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7147,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z514,(R Z4189 u90 90),Z514,Z514⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5325 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2260,Z6678,Z2260,Z2260⟩,⟨Z3228,Z7437,Z3228,Z3228⟩⟩,⟨⟨(R u93 Z641 93),Z4627,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1583 93),Z5632,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2478 u64 64),Z6801,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4848 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1844 u52 52),Z6042,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2741,Z6933,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5204 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),(R Z6410 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2952 121),Z7208,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,(R Z4289 u90 90),Z547,Z547⟩,⟨Z1369,(R Z5396 u90 90),Z1369,Z1369⟩,⟨Z2320,Z6732,Z2320,Z2320⟩,⟨(R Z3261 u125 125),Z7470,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),Z4659,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5687 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2506 u110 110),Z6826,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3471,(R Z7693 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R Z7745 u28 28),(R u65 Z19 65)⟩,⟨Z778,Z4714,Z778,Z778⟩,⟨(R u1 Z1669 1),Z5827,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2579,Z6851,Z2579,Z2579⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,(R Z5069 u84 84),Z961,Z961⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6142,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2843,Z7018,Z2843,Z2843⟩⟩,⟨⟨Z386,(R Z4002 u100 100),Z386,Z386⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2219 107),Z6530,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3048 121),Z7272,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z581,(R Z4421 u100 100),Z581,Z581⟩,⟨Z1439,(R Z5452 u100 100),Z1439,Z1439⟩,⟨(R Z2426 u43 43),Z6759,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3328,Z7546,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3609,Z7799,Z35⟩,⟨(R u78 Z800 78),Z4776,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u42 Z1726 42),Z5859,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2633,Z6871,Z2633,Z2633⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3808,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1046,(R Z5100 u84 84),Z1046,Z1046⟩,⟨(R u71 Z2012 71),Z6230,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,(R Z7097 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z436,(R Z4131 u84 84),Z436,Z436⟩,⟨(R u120 Z1223 120),Z5305,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u107 Z2238 107),Z6614,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u116 Z3117 116),Z7404,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z597,(R Z4487 u100 100),Z597,Z597⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨Z2451,(R Z6783 u28 28),Z2451,Z2451⟩,⟨Z3378,(R Z7591 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z853 65),Z4807,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R Z5990 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z6894,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1097 u30 30),(R Z5176 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2056 u38 38) u56 56),Z6354,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u57 Z2939 57),Z7155,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4206 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5348 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u107 Z2278 107),Z6706,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3234 u64 64),(R Z7448 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4632,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1589,Z5641,Z1589,Z1589⟩,⟨Z2486,Z6809,Z2486,Z2486⟩,⟨Z3430,Z7623,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z159,Z3712,Z159,Z159⟩,⟨(R Z915 u90 90),Z4882,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨Z2757,Z6941,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),Z5215,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6426,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z7220,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R Z4298 u90 90),Z553,Z553⟩,⟨Z1374,(R Z5401 u90 90),Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6738 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u126 Z3293 126),Z7493,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4670,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z5692 u100 100),Z1638,Z1638⟩,⟨(R u57 Z2515 57),Z6832,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3498,Z7706,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7713,(R u1 Z4 1)⟩,⟨(R u71 Z740 71),Z4679,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1650,(R Z5703 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2538 121),(R Z6839 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z164,Z3737,Z164,Z164⟩,⟨Z926,Z4890,Z926,Z926⟩,⟨(R u102 Z1903 102),Z6086,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6963,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u42 Z2147 42),(R Z6454 u28 28),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7243,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,Z4319,Z564,Z564⟩,⟨Z1384,(R Z5408 u90 90),Z1384,Z1384⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6743,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7512 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3550,(R Z7751 u28 28),(R u65 Z24 65)⟩,⟨Z783,(R (R Z4752 u84 84) u90 90),Z783,Z783⟩,⟨(R u65 Z1692 65),Z5837,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6858,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨Z247,Z3778,Z247,Z247⟩,⟨Z969,(R (R (R Z5076 u84 84) u90 90) u100 100),Z969,Z969⟩,⟨(R u7 Z1984 7),Z6166,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2851,Z7046,Z2851,Z2851⟩⟩,⟨⟨(R u1 Z401 1),Z4026,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1184,Z5291,Z1184,Z1184⟩,⟨(R u107 Z2224 107),(R Z6550 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z3059 121),Z7283,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z586,Z4445,Z586,Z586⟩,⟨(R Z1445 u84 84),Z5486,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2431,Z6771,Z2431,Z2431⟩,⟨Z3341,Z7558,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,Z7823,(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R Z4784 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5871,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u116 Z2642 116),Z6882,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z309 7),Z3824,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u93 Z1058 93),(R (R Z5132 u84 84) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2021 71),Z6294,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7121,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4166 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5314 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u42 Z2253 42),Z6638,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u62 Z3181 62),Z7415,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4498 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1571,(R Z5592 u100 100),Z1571,Z1571⟩,⟨Z2461,Z6788,Z2461,Z2461⟩,⟨Z3386,Z7598,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,Z4834,Z869,Z869⟩,⟨Z1825,Z6006,Z1825,Z1825⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6900,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R Z5193 u90 90),Z1105,Z1105⟩,⟨(R u102 Z2071 102),Z6374,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2944 57),Z7166,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4247,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1355,(R (R Z5361 u90 90) u100 100),Z1355,Z1355⟩,⟨Z2304,(R Z6721 u28 28),Z2304,Z2304⟩,⟨Z3254,Z7454,Z3254,Z3254⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4644,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u93 Z1595 93),Z5652,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2497,Z6814,Z2497,Z2497⟩,⟨Z3443,(R Z7644 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z7727,(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4689,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1654 u94 94),Z5818,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6843 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3750,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z938,Z4900,Z938,Z938⟩,⟨Z1923,Z6110,Z1923,Z1923⟩,⟨(R u62 Z2777 62),Z6979,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z364 71),Z3947,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z5246,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z6494 u28 28),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4346,Z574,Z574⟩,⟨Z1390,(R Z5414 u90 90),Z1390,Z1390⟩,⟨Z2404,Z6749,Z2404,Z2404⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3568,(R Z7759 u28 28),(R u65 Z28 65)⟩,⟨(R u78 Z788 78),(R Z4761 u84 84),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1700 65),Z5843,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z6863,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z3784,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z982,(R (R Z5084 u84 84) u90 90),Z982,Z982⟩,⟨(R u7 Z1992 7),Z6190,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2855 120),Z7061,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4043,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),Z5296,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2230 107),Z6570,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7322 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z590,Z4462,Z590,Z590⟩,⟨(R u93 Z1487 93),Z5492,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2435,Z6775,Z2435,Z2435⟩,⟨Z3355,Z7580,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3635,Z7843,(R u1 Z44 1)⟩,⟨(R u1 Z827 1),(R Z4792 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1787 u43 43),Z5962,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2646 116),Z6887,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z315 7),Z3835,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1072,(R Z5165 u84 84),Z1072,Z1072⟩,⟨Z2030,Z6318,Z2030,Z2030⟩,⟨(R u120 Z2914 120),(R Z7133 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z493,(R Z4183 u84 84),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5321 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u42 Z2257 42),Z6658,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u126 Z3200 126),Z7427,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4511 u100 100),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1580 93),Z5628,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2472,Z6793,Z2472,Z2472⟩,⟨Z3413,Z7608,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,(R Z4844 u100 100),Z882,Z882⟩,⟨Z1833,Z6026,Z1833,Z1833⟩,⟨Z2731,Z6920,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z5201 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6398,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7195,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4266 u90 90) u100 100),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1364 u28 28),(R Z5392 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z6727,Z2316,Z2316⟩,⟨(R Z3258 u125 125),Z7467,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4655,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,(R Z5683 u100 100),Z1606,Z1606⟩,⟨(R Z2502 u110 110),Z6822,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3449,(R Z7689 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R Z7741 u28 28),(R u1 Z16 1)⟩,⟨Z758,Z4702,Z758,Z758⟩,⟨Z1659,Z5823,Z1659,Z1659⟩,⟨Z2556,Z6848,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z954,(R (R Z5061 u84 84) u100 100),Z954,Z954⟩,⟨(R u102 Z1963 102),(R Z6130 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2836,(R Z6997 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z368 71),(R Z3986 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z5254 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6514,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u57 Z3033 57),Z7265,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z578,Z4354,Z578,Z578⟩,⟨Z1426,(R Z5446 u100 100),Z1426,Z1426⟩,⟨Z2417,(R Z6754 u28 28),Z2417,Z2417⟩,⟨Z3323,(R Z7530 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z7778,(R u65 Z32 65)⟩,⟨(R u78 Z797 78),(R Z4767 u84 84),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1712,Z5852,Z1712,Z1712⟩,⟨Z2629,Z6868,Z2629,Z2629⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3803,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1023,(R Z5095 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z6214,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2860 120),Z7078,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4126 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1212 120),Z5301,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2235 107),Z6598,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u116 Z3106 116),Z7379,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z594,(R Z4484 u100 100),Z594,Z594⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5498,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2440 107),Z6780,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),(R Z4797 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1791 u43 43),Z5978,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,(R Z6891 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R Z5171 u84 84),Z1082,Z1082⟩,⟨(R (R Z2053 u38 38) u56 56),Z6338,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u120 Z2924 120),Z7152,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4191 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1296,(R Z5326 u90 90),Z1296,Z1296⟩,⟨Z2262,Z6686,Z2262,Z2262⟩,⟨Z3231,Z7439,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z644 93),Z4628,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1584,Z5634,Z1584,Z1584⟩,⟨(R Z2479 u64 64),Z6802,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3425,Z7613,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨(R (R Z912 u84 84) u90 90),Z4877,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨Z2743,Z6935,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5206 u90 90),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6411 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2953 121),Z7210,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,(R Z4290 u90 90),Z548,Z548⟩,⟨Z1370,(R Z5397 u90 90),Z1370,Z1370⟩,⟨Z2321,Z6733,Z2321,Z2321⟩,⟨(R Z3263 u125 125),Z7471,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4666,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5688 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,(R Z6829 u28 28),Z2507,Z2507⟩,⟨Z3472,(R Z7694 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,(R Z7747 u28 28),(R u65 Z20 65)⟩,⟨(R Z779 u14 14),Z4715,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1672 1),Z5830,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6852,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),(R Z5071 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6150,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R Z2847 u56 56),Z7031,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z387,(R Z4004 u100 100),Z387,Z387⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2220 107),(R Z6534 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3055 121),Z7273,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z582,(R Z4422 u100 100),Z582,Z582⟩,⟨(R (R Z1441 u84 84) u90 90),Z5481,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),Z6760,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3331,Z7547,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3610,Z7808,(R u1 Z36 1)⟩,⟨Z804,Z4777,Z804,Z804⟩,⟨(R u42 Z1732 42),Z5862,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2634 u52 52),Z6873,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u102 Z292 102),Z3818,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1049 u29 29),(R Z5119 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2013 71),Z6238,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2865,Z7100,Z2865,Z2865⟩⟩,⟨⟨Z440,(R Z4138 u84 84),Z440,Z440⟩,⟨(R u120 Z1224 120),Z5306,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2239 107),Z6618,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3120,Z7406,Z3120,Z3120⟩⟩,⟨⟨Z598,(R Z4490 u100 100),Z598,Z598⟩,⟨Z1558,Z5505,Z1558,Z1558⟩,⟨Z2454,Z6784,Z2454,Z2454⟩,⟨Z3380,(R Z7592 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z854 65),Z4809,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z5991 u28 28),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6895,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1098 u30 30),(R Z5179 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u102 Z2058 102),Z6358,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z2940 57),Z7157,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z520,Z4222,Z520,Z520⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5355 u90 90) u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2287,Z6713,Z2287,Z2287⟩,⟨(R Z3235 u64 64),(R Z7449 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4634,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2487,Z6810,Z2487,Z2487⟩,⟨Z3433,Z7624,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z160,Z3713,Z160,Z160⟩,⟨(R (R Z916 u84 84) u90 90),Z4883,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1898 102),(R Z6062 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2758,Z6948,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),Z5216,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6430,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2961 121),Z7222,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z555,(R Z4299 u90 90),Z555,Z555⟩,⟨Z1375,(R Z5402 u90 90),Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),Z6739,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R u126 Z3294 126),Z7494,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4674,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R Z5694 u100 100),Z1639,Z1639⟩,⟨(R u57 Z2516 57),Z6833,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3500,Z7707,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,Z7714,(R u1 Z5 1)⟩,⟨(R u71 Z742 71),Z4686,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1651,(R Z5704 u100 100),Z1651,Z1651⟩,⟨(R u121 Z2541 121),(R Z6840 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z166,Z3738,Z166,Z166⟩,⟨Z928,Z4892,Z928,Z928⟩,⟨(R u102 Z1905 102),Z6090,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6964,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z3903 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u42 Z2149 42),Z6474,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7244,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4322 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1386,(R Z5410 u90 90),Z1386,Z1386⟩,⟨(R u62 (R u42 Z2360 42) 62),Z6744,(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7514,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,(R Z7753 u28 28),(R u65 Z25 65)⟩,⟨(R Z784 u14 14),(R Z4753 u84 84),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u65 Z1694 65),Z5839,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),Z6859,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z268 u14 14),Z3780,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z971,(R (R Z5080 u84 84) u90 90),Z971,Z971⟩,⟨(R u7 Z1986 7),Z6174,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2852 120),Z7048,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4030,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1193,Z5292,Z1193,Z1193⟩,⟨(R u107 Z2225 107),(R Z6554 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7284,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z587,Z4447,Z587,Z587⟩,⟨(R (R Z1446 u84 84) u90 90),Z5487,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u107 Z2432 107),Z6772,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3351,Z7561,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,Z7826,(R u1 Z41 1)⟩,⟨(R u1 Z819 1),(R Z4786 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z5875,Z1765,Z1765⟩,⟨(R u116 Z2643 116),Z6884,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z310 7),Z3825,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u93 Z1060 93),(R (R Z5134 u84 84) u100 100),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2022 71),Z6298,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7123,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4170 u84 84),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u57 Z1250 57),(R (R Z5315 u90 90) u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u42 Z2254 42),Z6642,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u62 Z3182 62),Z7416,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4506 u100 100),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1572,(R Z5596 u100 100),Z1572,Z1572⟩,⟨Z2463,Z6789,Z2463,Z2463⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z875,Z4836,Z875,Z875⟩,⟨Z1827,Z6010,Z1827,Z1827⟩,⟨Z2719,Z6910,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5195 u90 90),Z1108,Z1108⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6382,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R u57 Z2945 57),Z7167,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4248,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1358,(R (R Z5362 u90 90) u100 100),Z1358,Z1358⟩,⟨Z2308,Z6723,Z2308,Z2308⟩,⟨Z3255,Z7461,Z3255,Z3255⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4650,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1597,(R Z5680 u100 100),Z1597,Z1597⟩,⟨Z2498,Z6815,Z2498,Z2498⟩,⟨Z3445,(R Z7648 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R Z7734 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4691,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1655 u94 94),Z5819,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2548 121),(R Z6844 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3754,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z940,Z4903,Z940,Z940⟩,⟨(R u102 Z1951 102),Z6114,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u62 Z2781 62),Z6984,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z365 71),Z3955,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),(R Z5250 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R u42 Z2159 42) u58 58),Z6502,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u57 Z3022 57),(R Z7253 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z575,Z4347,Z575,Z575⟩,⟨Z1391,(R Z5417 u90 90),Z1391,Z1391⟩,⟨Z2409,Z6750,Z2409,Z2409⟩,⟨Z3319,(R Z7524 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3569,(R Z7760 u28 28),(R u65 Z29 65)⟩,⟨Z794,(R Z4762 u84 84),Z794,Z794⟩,⟨(R u65 Z1701 65),Z5845,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2611 u118 118),Z6864,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3786,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5086 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2856 120),(R Z7072 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4046,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u56 56),Z5297,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2232 107),Z6574,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7355 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z591,Z4463,Z591,Z591⟩,⟨(R u93 Z1490 93),Z5493,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2437,Z6776,Z2437,Z2437⟩,⟨Z3357,Z7581,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,Z7845,(R u65 Z62 65)⟩,⟨(R u65 Z840 65),(R Z4793 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u116 Z2647 116),Z6888,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z316 7),Z3837,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1076,(R Z5166 u84 84),Z1076,Z1076⟩,⟨Z2035,Z6322,Z2035,Z2035⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7138,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z496,(R Z4186 u84 84),Z496,Z496⟩,⟨(R u121 Z1277 121),(R Z5322 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u42 Z2258 42),Z6662,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R Z7434 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4622,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u93 Z1581 93),Z5630,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2475 u64 64),Z6795,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3417,Z7609,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3692,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,(R Z4845 u100 100),Z887,Z887⟩,⟨Z1836,Z6030,Z1836,Z1836⟩,⟨Z2735,Z6926,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z3876,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5202 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6402,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2949 121),Z7197,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z540,(R Z4286 u90 90),Z540,Z540⟩,⟨(R Z1365 u28 28),(R Z5393 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,Z6730,Z2318,Z2318⟩,⟨(R Z3259 u125 125),Z7468,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z713 7),Z4657,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,(R Z5685 u100 100),Z1614,Z1614⟩,⟨(R Z2503 u110 110),Z6823,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R Z7743 u28 28),(R u1 Z17 1)⟩,⟨Z768,Z4703,Z768,Z768⟩,⟨(R u1 Z1663 1),Z5824,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6849,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z956,(R Z5065 u84 84),Z956,Z956⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6134,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨Z2838,Z7009,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z369 71),(R Z3988 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5256 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2216 107),Z6518,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3045 121),Z7267,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z579,Z4356,Z579,Z579⟩,⟨Z1427,(R Z5447 u100 100),Z1427,Z1427⟩,⟨(R Z2423 u43 43),Z6756,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3326,Z7532,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,Z7787,(R u65 Z33 65)⟩,⟨(R u78 Z798 78),(R Z4768 u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u42 Z1714 42),Z5855,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2630,Z6869,Z2630,Z2630⟩⟩,⟨⟨(R u102 Z289 102),Z3805,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1030,(R Z5096 u84 84),Z1030,Z1030⟩,⟨(R u71 Z2007 71),Z6218,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2862,Z7088,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4127 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1217 120),Z5302,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 Z2236 107),Z6602,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u116 Z3114 116),Z7398,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z595,(R Z4485 u100 100),Z595,Z595⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5499,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u107 Z2444 107),Z6781,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),(R Z4798 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),Z5982,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,Z6892,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z5172 u84 84),Z1088,Z1088⟩,⟨(R (R Z2054 u38 38) u56 56),Z6346,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7153,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z517 u43 43),Z4194,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5345 u90 90),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2274 107),Z6690,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3232 u64 64),(R Z7444 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4630,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1586,Z5636,Z1586,Z1586⟩,⟨(R Z2480 u64 64),Z6807,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3427,Z7614,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z153,Z3708,Z153,Z153⟩,⟨(R Z913 u84 84),Z4879,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1893 u38 38),Z6050,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2744,Z6939,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z337 7),Z3880,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5207 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6418,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2955 121),Z7211,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,(R Z4294 u90 90),Z550,Z550⟩,⟨Z1372,(R Z5398 u90 90),Z1372,Z1372⟩,⟨Z2332,Z6735,Z2332,Z2332⟩,⟨(R u126 Z3291 126),Z7474,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4667,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5689 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),Z6830,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3475,Z7698,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7748 u28 28),(R u65 Z21 65)⟩,⟨(R Z780 u14 14),Z4719,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1674 1),Z5831,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6853,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3769,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),(R Z5072 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6151,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R Z2848 u56 56),Z7040,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨(R u107 Z2221 107),(R Z6538 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7274,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z583,Z4439,Z583,Z583⟩,⟨(R (R Z1442 u84 84) u90 90),Z5482,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2428 107),Z6761,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3333,Z7548,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,Z7809,(R u1 Z37 1)⟩,⟨Z809,Z4778,Z809,Z809⟩,⟨(R Z1735 u38 38),Z5864,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2635 u52 52),Z6874,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3821,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u93 Z1051 93),(R Z5121 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2016 71),(R Z6254 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2866,Z7102,Z2866,Z2866⟩⟩,⟨⟨(R u42 Z450 42),(R Z4139 u84 84),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u120 Z1228 120),Z5308,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u107 Z2240 107),Z6626,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7407,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z599,(R Z4492 u100 100),Z599,Z599⟩,⟨Z1560,Z5508,Z1560,Z1560⟩,⟨Z2455,Z6785,Z2455,Z2455⟩,⟨Z3382,(R Z7593 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z856 65),Z4811,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5994,Z1820,Z1820⟩,⟨(R u116 Z2694 116),Z6896,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u30 30),(R Z5181 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z6362 u28 28),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u57 Z2941 57),Z7158,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z522,Z4223,Z522,Z522⟩,⟨Z1341,(R (R Z5356 u90 90) u100 100),Z1341,Z1341⟩,⟨(R (R Z2294 u100 100) u106 106),Z6716,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3244,(R Z7450 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4635,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u93 Z1591 93),Z5646,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2488,Z6811,Z2488,Z2488⟩,⟨Z3434,Z7627,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,⟨Z917,Z4884,Z917,Z917⟩,⟨(R u102 Z1899 102),Z6070,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2761,(R Z6949 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z5218,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u42 Z2140 42),Z6434,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2962 121),Z7223,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,(R Z4300 u90 90),Z557,Z557⟩,⟨Z1376,(R Z5404 u90 90),Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),Z6740,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7496,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4675,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5696 u100 100),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6834,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3501,Z7708,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3512,Z7715,(R u1 Z6 1)⟩,⟨(R u71 Z745 71),Z4687,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R Z5707 u100 100),Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z6841 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z188 u84 84),Z3739,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z932,Z4893,Z932,Z932⟩,⟨Z1911,Z6098,Z1911,Z1911⟩,⟨(R (R Z2770 u118 118) u125 125),Z6965,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z3915,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u42 Z2151 42),Z6478,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z572 u28 28),Z4338,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1388,(R Z5411 u90 90),Z1388,Z1388⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,⟨(R u126 Z3306 126),Z7515,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨(R u78 Z785 78),(R Z4755 u84 84),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u65 Z1695 65),Z5841,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),Z6860,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3782,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z973,(R (R Z5081 u84 84) u90 90),Z973,Z973⟩,⟨(R u7 Z1987 7),Z6178,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2853 120),Z7049,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4034,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5293,Z1196,Z1196⟩,⟨(R u107 Z2226 107),(R Z6558 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z7289,Z3071,Z3071⟩⟩,⟨⟨Z588,Z4451,Z588,Z588⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2433 107),Z6773,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3352,(R Z7568 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7827,(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R Z4787 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1768,Z5954,Z1768,Z1768⟩,⟨(R u116 Z2644 116),Z6885,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z312 7),Z3830,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u93 Z1064 93),(R (R Z5136 u84 84) u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2023 71),Z6306,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 Z2912 120),(R Z7130 u28 28),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4176 u84 84),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u57 Z1251 57),(R Z5319 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2255 42),Z6650,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u62 Z3191 62),Z7418,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4508 u100 100),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1578,Z5625,Z1578,Z1578⟩,⟨Z2467,Z6790,Z2467,Z2467⟩,⟨Z3390,Z7606,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z877,(R Z4842 u100 100),Z877,Z877⟩,⟨Z1829,Z6014,Z1829,Z1829⟩,⟨Z2722,Z6912,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R (R Z5196 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u120 Z2076 120),Z6386,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2946 57),Z7181,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z531,(R Z4254 u90 90),Z531,Z531⟩,⟨Z1361,(R Z5390 u90 90),Z1361,Z1361⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,⟨Z3256,Z7463,Z3256,Z3256⟩⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨Z1598,(R Z5681 u100 100),Z1598,Z1598⟩,⟨Z2499,Z6817,Z2499,Z2499⟩,⟨Z3446,Z7668,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3524,(R Z7736 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4694,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1656 u94 94),Z5821,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2550 121),(R Z6845 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3756,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z942,(R Z5058 u84 84),Z942,Z942⟩,⟨(R u102 Z1954 102),Z6118,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u62 Z2790 62),(R Z6994 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3978 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),(R Z5251 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u42 Z2160 42) u58 58),Z6506,(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R u57 Z3029 57),Z7258,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z576,Z4350,Z576,Z576⟩,⟨Z1392,Z5437,Z1392,Z1392⟩,⟨Z2411,Z6751,Z2411,Z2411⟩,⟨Z3321,(R Z7526 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R Z7765 u28 28),(R u65 Z30 65)⟩,⟨(R u78 Z795 78),(R Z4764 u84 84),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1703 65),Z5848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6865,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z286 102),Z3789,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5087 u84 84) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6202,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2858 120),Z7074,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4047,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u56 56),Z5298,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2233 107),Z6582,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7357 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z592,Z4467,Z592,Z592⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5495,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u107 Z2438 107),Z6778,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3359,Z7583,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),(R Z4794 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1789 u43 43),Z5970,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2648 116),Z6889,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3839,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R Z5168 u84 84),Z1077,Z1077⟩,⟨Z2048,Z6330,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7145,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨Z499,(R Z4187 u84 84),Z499,Z499⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5323 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2259,Z6674,Z2259,Z2259⟩,⟨Z3211,Z7436,Z3211,Z3211⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4625,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u93 Z1582 93),Z5631,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2477 u64 64),(R Z6796 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3422,Z7611,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3694,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z4847 u100 100),Z897,Z897⟩,⟨(R Z1839 u52 52),Z6034,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2740,Z6932,Z2740,Z2740⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5203 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6406,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2951 121),Z7198,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,(R Z4288 u90 90),Z546,Z546⟩,⟨Z1368,(R Z5395 u90 90),Z1368,Z1368⟩,⟨Z2319,Z6731,Z2319,Z2319⟩,⟨(R Z3260 u125 125),Z7469,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),Z4658,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5686 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z6824,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3470,(R Z7692 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3530,(R Z7744 u28 28),(R u1 Z18 1)⟩,⟨Z777,Z4707,Z777,Z777⟩,⟨(R u1 Z1666 1),Z5826,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2567,Z6850,Z2567,Z2567⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R Z5066 u84 84),Z958,Z958⟩,⟨(R (R u102 Z1973 102) u118 118),Z6138,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2839,Z7017,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z370 71),Z3990,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R Z5257 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2217 107),Z6522,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7268,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z580,Z4363,Z580,Z580⟩,⟨Z1430,(R Z5448 u100 100),Z1430,Z1430⟩,⟨(R Z2424 u43 43),Z6757,(R Z2424 u43 43),(R Z2424 u43 43)⟩,⟨Z3327,Z7539,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,Z7798,(R u65 Z34 65)⟩,⟨(R u78 Z799 78),(R Z4772 u100 100),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u42 Z1720 42),Z5858,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2632,Z6870,Z2632,Z2632⟩⟩,⟨⟨(R u78 Z290 78),Z3806,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1044 u29 29),(R Z5098 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2010 71),Z6222,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z7090,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4130 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5303,Z1222,Z1222⟩,⟨(R u107 Z2237 107),Z6610,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u116 Z3115 116),Z7400,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z596,(R Z4486 u100 100),Z596,Z596⟩,⟨(R (R u93 Z1499 93) u125 125),Z5502,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 Z2446 107),Z6782,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3376,(R Z7590 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),(R Z4801 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z5986,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,Z6893,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1089,(R Z5174 u84 84),Z1089,Z1089⟩,⟨(R Z2055 u56 56),Z6350,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2938 57),Z7154,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4203,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5346 u90 90),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2275 107),Z6698,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3233 u64 64),(R Z7446 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4631,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1588,Z5639,Z1588,Z1588⟩,⟨Z2485,(R Z6808 u28 28),Z2485,Z2485⟩,⟨Z3428,Z7615,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z156,Z3710,Z156,Z156⟩,⟨(R (R Z914 u84 84) u90 90),Z4881,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1894 u38 38),Z6054,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2745,Z6940,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6422,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2956 121),(R Z7217 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,(R Z4297 u90 90),Z551,Z551⟩,⟨Z1373,(R Z5399 u90 90),Z1373,Z1373⟩,⟨Z2336,Z6737,Z2336,Z2336⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7491 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4668,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5691 u100 100),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3489,Z7705,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R Z7749 u28 28),(R u65 Z22 65)⟩,⟨(R Z781 u14 14),Z4731,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R u1 Z1675 1),Z5833,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6856,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3775,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z5073 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z6154,Z1977,Z1977⟩,⟨(R Z2849 u56 56),(R Z7043 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨(R u107 Z2222 107),(R Z6542 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z3057 121),Z7275,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z584,Z4442,Z584,Z584⟩,⟨(R Z1443 u90 90),Z5483,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2429,Z6763,Z2429,Z2429⟩,⟨Z3337,Z7549,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z7812,(R u1 Z38 1)⟩,⟨Z811,Z4780,Z811,Z811⟩,⟨(R u102 Z1744 102),Z5865,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2637 u52 52),Z6878,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3822,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1054 93),(R (R Z5130 u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2018 71),Z6262,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2877,Z7106,Z2877,Z2877⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4142 u84 84) u100 100),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R Z1229 u84 84),Z5309,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2241 107),Z6630,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7412,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4494 u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1562,(R Z5590 u100 100),Z1562,Z1562⟩,⟨Z2458,Z6786,Z2458,Z2458⟩,⟨Z3384,(R Z7594 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z859,(R Z4826 u100 100),Z859,Z859⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6897,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),(R Z5182 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u120 Z2064 120),Z6366,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2942 57),Z7163,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u107 Z523 107),Z4234,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1352,(R (R Z5357 u90 90) u100 100),Z1352,Z1352⟩,⟨Z2295,Z6718,Z2295,Z2295⟩,⟨Z3246,(R Z7452 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4642,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u93 Z1592 93),Z5648,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2489,Z6812,Z2489,Z2489⟩,⟨Z3439,Z7629,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z162,Z3733,Z162,Z162⟩,⟨Z921,Z4885,Z921,Z921⟩,⟨(R u102 Z1900 102),Z6074,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2764,Z6952,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),Z5220,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u42 Z2141 42),Z6438,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2963 121),Z7233,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z559,(R Z4307 u90 90),Z559,Z559⟩,⟨Z1379,(R Z5406 u90 90),Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z6741,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u126 Z3302 126),Z7497,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4677,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R Z5697 u100 100),Z1642,Z1642⟩,⟨Z2530,Z6835,Z2530,Z2530⟩,⟨Z3503,Z7709,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42148 ok42148)
