import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s25430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12886179880) (lf 90117) (lf 90117)) (node (lf 5033730115) (lf 918834385582129206) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941383) (lf 1103492968507588616) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457393) (lf 792714901499101204) (lf 3457393) (lf 3457393))) (node (node (lf 139275) (lf 116558702395476) (lf 139275) (lf 139275)) (node (lf 13691871426) (lf 1026938375267713110) (lf 13691871426) (lf 13691871426)) (node (lf 2007219) (lf 138000520839194) (lf 2007219) (lf 2007219)) (node (lf 116559775957003) (lf 7674638258362913259556) (lf 116559775957003) (lf 116559775957003))) (node (node (lf 11476967587) (lf 12885639208) (lf 11476967587) (lf 11476967587)) (node (lf 14430150867) (lf 136352327729258) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 138000521216048) (lf 3178761) (lf 3178761)) (lf 123152416636939)) (node (node (lf 1062946280693858444) (lf 12483657818) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224275530) (lf 1008923971389489238) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 792708304429301768) (lf 3350935) (lf 3350935)) (lf 12482986008))) (node (node (node (lf 106663500726404) (lf 123156846313568) (lf 106663500726404) (lf 106663500726404)) (node (lf 55531042021381) (lf 8265105215404137693238) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098570) (lf 1103478675124649996) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 101165002375188) (lf 3416479) (lf 3416479))) (node (node (lf 12013707411) (lf 1026943870812586080) (lf 12013707411) (lf 12013707411)) (node (lf 130306155323595) (lf 125356808683620) (lf 130306155323595) (lf 130306155323595)) (node (lf 991351) (lf 1103490771363348516) (lf 991351) (lf 991351)) (node (lf 125356808634375) (lf 7305703377987562766374) (lf 125356808634375) (lf 125356808634375))) (node (node (lf 94569074278532) (lf 116554273030184) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311307415701) (lf 8412724216084984234060) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 138001863180350) (lf 3293455) (lf 3293455)) (lf 116558702215192)) (node (node (lf 1369155862660497424) (lf 112161729495116) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 6376087639) (lf 1117015860944044122) (lf 6376087639) (lf 6376087639)) (node (lf 3211601) (lf 936849886690279432) (lf 3211601) (lf 3211601)) (lf 136352327729176))) (node (node (node (lf 11074117765) (lf 1080963976596946998) (lf 11074117765) (lf 11074117765)) (node (lf 1630279) (lf 1035927976967716918) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 1103473178103300116) (lf 7584210991) (lf 7584210991)) (node (lf 6039994379) (lf 972867685371379734) (lf 6039994379) (lf 6039994379))) (node (node (lf 954848892909928580) (lf 12483657768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5436465227) (lf 116561118183508) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 137999849865254) (lf 1117028512710705334) (lf 1117028512710705334)) (node (lf 1026932871938015243) (lf 7969903260431649685546) (lf 1026932871938015243) (lf 1026932871938015243))) (node (node (lf 126456052375714) (lf 7114276904) (lf 126456052375714) (lf 126456052375714)) (node (lf 1108004270019068102) (lf 8486466160781729382484) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3277083) (lf 1130517868967493702) (lf 3277083) (lf 3277083)) (lf 123151745089560)) (node (node (lf 417829) (lf 125355869110362) (lf 417829) (lf 417829)) (node (lf 7181492323) (lf 1080987063388291168) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 666609714825691148) (lf 3391835) (lf 3391835)) (lf 1080980466318344216))) (node (node (node (lf 1122436) (lf 123158188490848) (lf 1122436) (lf 1122436)) (node (lf 1777863) (lf 954875283671515212) (lf 1777863) (lf 1777863)) (node (lf 16175194289) (lf 16443179030) (lf 16175194289) (lf 16175194289)) (node (lf 11543052299) (lf 118753564753942) (lf 11543052299) (lf 11543052299))) (node (node (lf 1270064574753816586) (lf 1026920777309929512) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12396644407632502292496) (lf 126456722931802) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7449862207) (lf 1130512369530224682) (lf 7449862207) (lf 7449862207)) (node (lf 1008923970718318603) (lf 108863999950918) (lf 1008923970718318603) (lf 1008923970718318603))) (node (node (lf 102266125508770) (lf 1117024657037197352) (lf 102266125508770) (lf 102266125508770)) (node (lf 66526963769369) (lf 1026937270387376212) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211569) (lf 1130534362850115672) (lf 3211569) (lf 3211569)) (lf 102266795638808)) (node (node (lf 136902151184567) (lf 1008908583326974006) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369543845) (lf 137997836271624) (lf 15369543845) (lf 15369543845)) (node (lf 3457381) (lf 882806691430170636) (lf 3457381) (lf 3457381)) (lf 1035951066443415576)))) (node (node (node (node (lf 155659) (lf 10469720104) (lf 155659) (lf 155659)) (node (lf 13356277955) (lf 918834386655871030) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 1103500665089097736) (lf 16711999717) (lf 16711999717)) (node (lf 3391859) (lf 7969732111551181389844) (lf 3391859) (lf 3391859))) (node (node (lf 647215) (lf 1008923974744932438) (lf 647215) (lf 647215)) (node (lf 1663170) (lf 1117010367815286870) (lf 1663170) (lf 1663170)) (node (lf 2023603) (lf 138001997414426) (lf 2023603) (lf 2023603)) (node (lf 11543592971) (lf 972878685588357156) (lf 11543592971) (lf 11543592971))) (node (node (lf 12013854883) (lf 12885770280) (lf 12013854883) (lf 12013854883)) (node (lf 1744981) (lf 954875278302806092) (lf 1744981) (lf 1744981)) (node (lf 3293449) (lf 16845832254) (lf 3293449) (lf 3293449)) (lf 125351439925259)) (node (node (lf 7449485359) (lf 12483657834) (lf 7449485359) (lf 7449485359)) (node (lf 12765570287405265141786) (lf 1026938369899003990) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227973) (lf 828752500516749320) (lf 3227973) (lf 3227973)) (lf 12483117080))) (node (node (node (lf 2483101701) (lf 131952939335792) (lf 2483101701) (lf 2483101701)) (node (lf 15369543875) (lf 9150548930943806783542) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 137998105034764) (lf 16175177957) (lf 16175177957)) (node (lf 3441023) (lf 972878684514615316) (lf 3441023) (lf 3441023))) (node (node (lf 1677893651) (lf 1117015863360159840) (lf 1677893651) (lf 1677893651)) (node (lf 130306155323589) (lf 131953878499434) (lf 130306155323589) (lf 130306155323589)) (node (lf 974951) (lf 1103500666968145956) (lf 974951) (lf 974951)) (node (lf 116561118134283) (lf 891813892429758502) (lf 116561118134283) (lf 116561118134283))) (node (node (lf 125355869642884) (lf 116555346772008) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002017000365523092) (lf 9150593979034708475980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 138002668585022) (lf 3227925) (lf 3227925)) (lf 125354795368472)) (node (node (lf 16107577516) (lf 1008922876307046484) (lf 16107577516) (lf 16107577516)) (node (lf 53332690018385) (lf 1117018059967332442) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391829) (lf 7674737322161552801800) (lf 3391829) (lf 3391829)) (lf 1008918473160097816))) (node (node (node (lf 13221798021) (lf 116560716070996) (lf 13221798021) (lf 13221798021)) (node (lf 12027736550504384708614) (lf 1116992771199942710) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927759) (lf 1103490770289606676) (lf 7449927759) (lf 7449927759)) (node (lf 131948911722507) (lf 936839987327189014) (lf 131948911722507) (lf 131948911722507))) (node (node (lf 10256777027746147745798) (lf 117659287601192) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5302214727) (lf 116561118314580) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 1103492970520854566) (lf 206716307161176) (lf 206716307161176)) (node (lf 963886874261880839) (lf 972878686393663536) (lf 963886874261880839) (lf 963886874261880839))) (node (node (lf 22542605918217) (lf 1035951066443415592) (lf 22542605918217) (lf 22542605918217)) (node (lf 135254427492550) (lf 1008922871206723668) (lf 135254427492550) (lf 135254427492550)) (node (lf 3211559) (lf 1103512763877933126) (lf 3211559) (lf 3211559)) (lf 131948911853592)) (node (node (lf 1499191) (lf 1026943871886327904) (lf 1499191) (lf 1499191)) (node (lf 7181459491) (lf 8855473108646722584676) (lf 7181459491) (lf 7181459491)) (node (lf 3277151) (lf 7969660049559096819724) (lf 3277151) (lf 3277151)) (lf 1026938369496236056))) (node (node (node (lf 614411) (lf 131954281513072) (lf 614411) (lf 614411)) (node (lf 14027366537) (lf 112162669150284) (lf 14027366537) (lf 14027366537)) (node (lf 1085498367919390896) (lf 138001863180310) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 112155286634503) (lf 101166210138138) (lf 112155286634503) (lf 112155286634503))) (node (node (lf 121506572181645) (lf 112162668904488) (lf 121506572181645) (lf 121506572181645)) (node (lf 16174948557) (lf 1026943873228505184) (lf 16174948557) (lf 16174948557)) (node (lf 3187075) (lf 1130534359763107882) (lf 3187075) (lf 3187075)) (node (lf 1117010363385823243) (lf 114361558089808) (lf 1117010363385823243) (lf 1117010363385823243))) (node (node (lf 130304007577771) (lf 954863188104085558) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564384981) (lf 8855473099850629562452) (lf 14564384981) (lf 14564384981)) (node (lf 3375413) (lf 7453115184498247565320) (lf 3375413) (lf 3375413)) (lf 963870381587218456)) (node (node (lf 16644513974) (lf 918839889314283574) (lf 16644513974) (lf 16644513974)) (node (lf 61029808136231) (lf 1103473177297993736) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408231) (lf 909804096851623948) (lf 3408231) (lf 3408231)) (lf 1035953265466703896)))) (node (node (node (node (lf 548899) (lf 10469851176) (lf 548899) (lf 548899)) (node (lf 15235342531) (lf 954863182601158710) (lf 15235342531) (lf 15235342531)) (node (lf 2040039) (lf 1103512759717183496) (lf 2040039) (lf 2040039)) (node (lf 3375481) (lf 828753600833699860) (lf 3375481) (lf 3375481))) (node (node (lf 5435957261) (lf 1080981568782991446) (lf 5435957261) (lf 5435957261)) (node (lf 42336231399437) (lf 12483117146) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859795) (lf 16845094938) (lf 1859795) (lf 1859795)) (node (lf 918834384642424839) (lf 891802892481642532) (lf 918834384642424839) (lf 918834384642424839))) (node (node (lf 8338730055520019054755) (lf 112156226453544) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531272257522516036) (lf 8412679180088710447180) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244301) (lf 134704134553680) (lf 3244301) (lf 3244301)) (lf 1117019159478976523)) (node (node (lf 4228243495) (lf 117660630483030) (lf 4228243495) (lf 4228243495)) (node (lf 14832804045) (lf 8855473100950141190230) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 828753600028393480) (lf 3227975) (lf 3227975)) (lf 116561118134296))) (node (node (node (lf 4630618117) (lf 918834390011314230) (lf 4630618117) (lf 4630618117)) (node (lf 15369674949) (lf 1116992771199811638) (lf 15369674949) (lf 15369674949)) (node (lf 15906676909) (lf 1103496267310956556) (lf 15906676909) (lf 15906676909)) (node (lf 100059182202887) (lf 7969903248337021779988) (lf 100059182202887) (lf 100059182202887))) (node (node (lf 5704425477) (lf 1117018062383415396) (lf 5704425477) (lf 5704425477)) (node (lf 121509793800333) (lf 112163071672396) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647)) (node (lf 125357211287559) (lf 101166210596902) (lf 125357211287559) (lf 125357211287559))) (node (node (lf 56628540203047) (lf 1008923970718318632) (lf 56628540203047) (lf 56628540203047)) (node (lf 52232775721031) (lf 1035940071595622476) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 138004682096702) (lf 3293463) (lf 3293463)) (lf 136349911810072)) (node (node (lf 450611) (lf 1117009267364134996) (lf 450611) (lf 450611)) (node (lf 15101305041) (lf 136347495776346) (lf 15101305041) (lf 15101305041)) (node (lf 3539285) (lf 1071931485487611912) (lf 3539285) (lf 3539285)) (lf 1080976068271767576))) (node (node (node (lf 319495) (lf 125356809093220) (lf 319495) (lf 319495)) (node (lf 126458200121538) (lf 117660630597718) (lf 126458200121538) (lf 126458200121538)) (node (lf 16108085478) (lf 1103512760522489876) (lf 16108085478) (lf 16108085478)) (node (lf 11544002571) (lf 972874282441244694) (lf 11544002571) (lf 11544002571))) (node (node (lf 48929945346069) (lf 11543593000) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449731143) (lf 1008923977160851542) (lf 7449731143) (lf 7449731143)) (node (lf 1121531563521802424) (lf 134701315244070) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1008922871206674443) (lf 1071953475720167472) (lf 1008922871206674443) (lf 1008922871206674443))) (node (node (lf 1333088032240467976) (lf 1035953265466703912) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 66526426882133) (lf 1080980466318393428) (lf 66526426882133) (lf 66526426882133)) (node (lf 3408169) (lf 1103512764146368586) (lf 3408169) (lf 3408169)) (lf 12886310936)) (node (node (lf 11437512780695877238806) (lf 1080989266438127716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 1117019159479009382) (lf 15504007363) (lf 15504007363)) (node (lf 3408225) (lf 7453223273088327909388) (lf 3408225) (lf 3408225)) (lf 1117010363385823256))) (node (node (node (lf 95118293049477) (lf 1035940074951065676) (lf 95118293049477) (lf 95118293049477)) (node (lf 1777873) (lf 116560715530324) (lf 1777873) (lf 1777873)) (node (lf 811091) (lf 138002668584982) (lf 811091) (lf 811091)) (node (lf 117653515862027) (lf 7969741127546529169444) (lf 117653515862027) (lf 117653515862027))) (node (node (lf 15101075613) (lf 125356808634408) (lf 15101075613) (lf 15101075613)) (node (lf 1728595) (lf 1035953271506518116) (lf 1728595) (lf 1728595)) (node (lf 3260675) (lf 1103489672657010736) (lf 3260675) (lf 3260675)) (node (lf 7114276875) (lf 7969930296323065118788) (lf 7114276875) (lf 7114276875))) (node (node (lf 97318390243469) (lf 1026920782142144566) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101272277) (lf 9150666041026793046100) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 6124985639985762959368) (lf 3522869) (lf 3522869)) (lf 1035927976698888216)) (node (node (lf 16778748074) (lf 1008911881861857334) (lf 16778748074) (lf 16778748074)) (node (lf 13208400242012120989734) (lf 1130500272620437512) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391851) (lf 765693303332192276) (lf 3391851) (lf 3391851)) (lf 1080990361923141656)))) (node (node (node (node (lf 1597573) (lf 12483657884) (lf 1597573) (lf 1597573)) (node (lf 55530505150531) (lf 954863183674900534) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040049) (lf 137998104739852) (lf 2040049) (lf 2040049)) (node (lf 3473785) (lf 7969741118750436147220) (lf 3473785) (lf 3473785))) (node (node (lf 1204243) (lf 126454307012698) (lf 1204243) (lf 1204243)) (node (lf 1495237412451287052) (lf 1035951072080609376) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2040053) (lf 134702523777060) (lf 2040053) (lf 2040053)) (node (lf 1008906378532012043) (lf 972867685774458916) (lf 1008906378532012043) (lf 1008906378532012043))) (node (node (lf 6778298373) (lf 112157300195368) (lf 6778298373) (lf 6778298373)) (node (lf 119311307530389) (lf 1026932871938129996) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 16845832286) (lf 3162383) (lf 3162383)) (lf 11544002584)) (node (node (lf 62125695688745) (lf 126456723505254) (lf 62125695688745) (lf 62125695688745)) (node (lf 53332690034775) (lf 1026943867054456922) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375437) (lf 828759097586614280) (lf 3375437) (lf 3375437)) (lf 125357211287576))) (node (node (node (lf 10000343173) (lf 1008906382558887990) (lf 10000343173) (lf 10000343173)) (node (lf 117111747289221) (lf 8855446061760190873654) (lf 117111747289221) (lf 117111747289221)) (node (lf 7584211051) (lf 134700106694676) (lf 7584211051) (lf 7584211051)) (node (lf 12885098503) (lf 1071938082557378580) (lf 12885098503) (lf 12885098503))) (node (node (lf 85771907383428) (lf 131951865233514) (lf 85771907383428) (lf 85771907383428)) (node (lf 8707800064226900869260) (lf 112163071803468) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712130743) (lf 1130500274633703462) (lf 16712130743) (lf 16712130743)) (node (lf 131954281152523) (lf 7969885243834116915238) (lf 131954281152523) (lf 131954281152523))) (node (node (lf 88859811120685952352403462) (lf 1080981565829988392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 47834326425623) (lf 9150666036628746534988) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522841) (lf 134703328510020) (lf 3522841) (lf 3522841)) (lf 112155286634520)) (node (node (lf 12282388643) (lf 1035945573582946390) (lf 12282388643) (lf 12282388643)) (node (lf 6913040483) (lf 8855464099248444571744) (lf 6913040483) (lf 6913040483)) (node (lf 3539287) (lf 6124985642184786214924) (lf 3539287) (lf 3539287)) (lf 1008922871206674456))) (node (node (node (lf 79790579942186610048679940) (lf 136351925371000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 13356277897) (lf 126456723619942) (lf 13356277897) (lf 13356277897)) (node (lf 202317723713616) (lf 134701314785302) (lf 202317723713616) (lf 202317723713616)) (node (lf 125354795368459) (lf 12348801046) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 1261056275853262868) (lf 105565330522152) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 62128917192783) (lf 1080981571198910550) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007277) (lf 1103478677137915946) (lf 2007277) (lf 2007277)) (node (lf 116555346771979) (lf 909834889216999492) (lf 116555346771979) (lf 116555346771979))) (node (node (lf 10994736874783047434250) (lf 126450951569448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 66526426882073) (lf 1008922871877861460) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 1130534362313244752) (lf 3195179) (lf 3195179)) (lf 123156845821976)) (node (node (lf 135252279746738) (lf 105565600006198) (lf 135252279746738) (lf 135252279746738)) (node (lf 195719848542276) (lf 1130480481410842632) (lf 195719848542276) (lf 195719848542276)) (node (lf 3514795) (lf 7969741114352389636108) (lf 3514795) (lf 3514795)) (lf 7114276888))) (node (node (node (lf 94568470126724) (lf 116558702264404) (lf 94568470126724) (lf 94568470126724)) (node (lf 972891882010476680) (lf 1080980471284629588) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2023669) (lf 138004682096662) (lf 2023669) (lf 2023669)) (node (lf 12886310919) (lf 7969759141945038684196) (lf 12886310919) (lf 12886310919))) (node (node (lf 2885984291) (lf 136351925076008) (lf 2885984291) (lf 2885984291)) (node (lf 5704933395) (lf 126456722964582) (lf 5704933395) (lf 5704933395)) (node (lf 3482023) (lf 1130514568956166192) (lf 3482023) (lf 3482023)) (node (lf 1026943867054456843) (lf 7969930297422576746566) (lf 1026943867054456843) (lf 1026943867054456843))) (node (node (lf 792728653582860428) (lf 12886425772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1117015867454570708) (lf 1080981565830021206) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 666607517949919240) (lf 3522871) (lf 3522871)) (lf 12886425624)) (node (node (lf 12953526449) (lf 1080969475899916342) (lf 12953526449) (lf 12953526449)) (node (lf 16040911047) (lf 137997836599304) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 972858889278242836) (lf 3285391) (lf 3285391)) (lf 1117024657037197336))))) (node (node (node (node (node (lf 155653) (lf 112160655638568) (lf 155653) (lf 155653)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130514566271811592) (lf 131407143297191) (lf 131407143297191)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023))) (node (node (lf 385041) (lf 1080980469271363668) (lf 385041) (lf 385041)) (node (lf 13691871426) (lf 1035945574522470486) (lf 13691871426) (lf 13691871426)) (node (lf 2056439) (lf 16443179034) (lf 2056439) (lf 2056439)) (node (lf 11543461899) (lf 7969786163542802956324) (lf 11543461899) (lf 11543461899))) (node (node (lf 12013838499) (lf 123158187999272) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 954875277229064268) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 1103512762401538096) (lf 3211529) (lf 3211529)) (lf 1080987063388209163)) (node (node (lf 3288719403) (lf 123157785968736) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224275482) (lf 8855446079352376918102) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 101164196741128) (lf 3547567) (lf 3547567)) (lf 123157785346072))) (node (node (node (lf 1089541) (lf 125355869569124) (lf 1089541) (lf 1089541)) (node (lf 11953868503918561476612) (lf 8412679167994082541622) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630363545429098538) (lf 1130500272888872972) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3359103) (lf 882806691967041556) (lf 3359103) (lf 3359103))) (node (node (lf 14161191059) (lf 1035951070067343456) (lf 14161191059) (lf 14161191059)) (node (lf 114912724082829) (lf 1080989267377651812) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 1103492970386636836) (lf 8121147495) (lf 8121147495)) (node (lf 125356808634379) (lf 7969786164642314584102) (lf 125356808634379) (lf 125356808634379))) (node (node (lf 125355869642914) (lf 1008922871206674472) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406084) (lf 8486511192379956658252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 134703462531134) (lf 3326223) (lf 3326223)) (lf 117658213859352)) (node (node (lf 11216124826914795094032) (lf 1008918478260535372) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6376087631) (lf 1035953265466703962) (lf 6376087631) (lf 6376087631)) (node (lf 3244369) (lf 972878683709308936) (lf 3244369) (lf 3244369)) (lf 954875276826345496))) (node (node (node (lf 13221601413) (lf 1116992773615976502) (lf 13221601413) (lf 13221601413)) (node (lf 56630687948871) (lf 8855473083357955145782) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960551) (lf 1103478675661520916) (lf 7449960551) (lf 7449960551)) (node (lf 123151744958475) (lf 90166262005782) (lf 123151744958475) (lf 123151744958475))) (node (node (lf 116558702747780) (lf 12886310952) (lf 116558702747780) (lf 116558702747780)) (node (lf 5436465223) (lf 1008922877649223764) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 1103489671985922086) (lf 2039929) (lf 2039929)) (node (lf 112157300195335) (lf 909820589526040618) (lf 112157300195335) (lf 112157300195335))) (node (node (lf 15436529831) (lf 131948912263208) (lf 15436529831) (lf 15436529831)) (node (lf 118761685926086) (lf 963886875604074580) (lf 118761685926086) (lf 118761685926086)) (node (lf 3293467) (lf 1103500669249847366) (lf 3293467) (lf 3293467)) (lf 125351036780568)) (node (node (lf 417813) (lf 126455380754522) (lf 417813) (lf 417813)) (node (lf 6913024067) (lf 1117015860944126048) (lf 6913024067) (lf 6913024067)) (node (lf 3440987) (lf 7231790286609372577804) (lf 3440987) (lf 3440987)) (lf 1117009263874179096))) (node (node (node (lf 106507) (lf 125357211746404) (lf 106507) (lf 106507)) (node (lf 14564253833) (lf 963882482926272588) (lf 14564253833) (lf 14564253833)) (node (lf 132507191877809) (lf 16845832214) (lf 132507191877809) (lf 132507191877809)) (node (lf 100059182333959) (lf 1071975465952673814) (lf 100059182333959) (lf 100059182333959))) (node (node (lf 10537312397) (lf 1035927976698888232) (lf 10537312397) (lf 10537312397)) (node (lf 12396716465226540220432) (lf 12885770330) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 210014640652382) (lf 1130514568553513002) (lf 210014640652382) (lf 210014640652382)) (node (lf 117654858416139) (lf 1071965575314260038) (lf 117654858416139) (lf 117654858416139))) (node (node (lf 12483649698) (lf 102266796605494) (lf 12483649698) (lf 12483649698)) (node (lf 12691792317210438565912) (lf 8855464092651374805076) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244337) (lf 134706147213406) (lf 3244337) (lf 3244337)) (lf 105565330522136)) (node (node (lf 12886417590) (lf 1035930181091246134) (lf 12886417590) (lf 12886417590)) (node (lf 9003074083391570215076) (lf 137997836304392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506533) (lf 909828289194442764) (lf 3506533) (lf 3506533)) (lf 123152416636952)))) (node (node (node (node (lf 548875) (lf 123155772080168) (lf 548875) (lf 548875)) (node (lf 13624713411) (lf 8855355989767643299894) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 1130522262853320712) (lf 1892581) (lf 1892581)) (node (lf 3424627) (lf 738671709057744916) (lf 3424627) (lf 3424627))) (node (node (lf 9961593105863934033926) (lf 1026938373254447190) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1679437) (lf 123157785346138) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 138002265882650) (lf 2056419) (lf 2056419)) (node (lf 131952938975243) (lf 101166076379172) (lf 131952938975243) (lf 131952938975243))) (node (node (lf 15235080355) (lf 131954281152552) (lf 15235080355) (lf 15235080355)) (node (lf 48933972369429) (lf 8855392030659290234956) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326217) (lf 134703329247300) (lf 3326217) (lf 3326217)) (lf 1080989262411497483)) (node (node (lf 3154468903) (lf 131953878990960) (lf 3154468903) (lf 3154468903)) (node (lf 15101305045) (lf 8855464093750886432854) (lf 15101305045) (lf 15101305045)) (node (lf 3342661) (lf 7305649318299359805448) (lf 3342661) (lf 3342661)) (lf 131953878499352))) (node (node (node (lf 4630585349) (lf 136350985846904) (lf 4630585349) (lf 4630585349)) (node (lf 117111747289283) (lf 1008906378532306998) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177933) (lf 1103490769752735756) (lf 16175177933) (lf 16175177933)) (node (lf 3473791) (lf 101165002637332) (lf 3473791) (lf 3473791))) (node (node (lf 5704425491) (lf 1035953269090599012) (lf 5704425491) (lf 5704425491)) (node (lf 114912724033677) (lf 136351925076074) (lf 114912724033677) (lf 114912724033677)) (node (lf 974935) (lf 134701181026340) (lf 974935) (lf 974935)) (node (lf 12885639175) (lf 909828290939273254) (lf 12885639175) (lf 12885639175))) (node (node (lf 56627600613411) (lf 1080980466318344232) (lf 56627600613411) (lf 56627600613411)) (node (lf 9003002018649834291348) (lf 8486529206778466173004) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162391) (lf 134704670638142) (lf 3162391) (lf 3162391)) (lf 126454307012632)) (node (node (lf 16107700401) (lf 1026937274816561236) (lf 16107700401) (lf 16107700401)) (node (lf 1585320401457315920) (lf 126450951569498) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424597) (lf 7969930263337716285448) (lf 3424597) (lf 3424597)) (lf 1026932871938015256))) (node (node (node (lf 7231862348606289805445) (lf 117660227698774) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12027736550504854511622) (lf 9150666024534118629430) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16108085478) (lf 1103496267847827476) (lf 16108085478) (lf 16108085478)) (node (lf 136347495104523) (lf 972868784883023894) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 10256777044238889312262) (lf 11543461928) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 6375989323) (lf 1080980471687282772) (lf 6375989323) (lf 6375989323)) (node (lf 25233924184) (lf 1130514568285077542) (lf 25233924184) (lf 25233924184)) (node (lf 963886874261880843) (lf 101166881685552) (lf 963886874261880843) (lf 963886874261880843))) (node (node (lf 26940786663433) (lf 123152416636968) (lf 26940786663433) (lf 26940786663433)) (node (lf 135254360342726) (lf 1026937269984641108) (lf 135254360342726) (lf 135254360342726)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943)) (lf 136347495235608)) (node (node (lf 34638307581975) (lf 123156845903968) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 1080989262411546724) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 666609716973174796) (lf 3318163) (lf 3318163)) (lf 1035945568885194776))) (node (node (node (lf 1155085) (lf 136352328024184) (lf 1155085) (lf 1155085)) (node (lf 1777861) (lf 1080976073238118476) (lf 1777861) (lf 1777861)) (node (lf 974947) (lf 134703462531094) (lf 974947) (lf 974947)) (node (lf 112155286634507) (lf 114361557975066) (lf 112155286634507) (lf 112155286634507))) (node (node (lf 120956816359564) (lf 116560715481128) (lf 120956816359564) (lf 120956816359564)) (node (lf 132506252353741) (lf 1035951072483262560) (lf 132506252353741) (lf 132506252353741)) (node (lf 3195139) (lf 134702523875376) (lf 3195139) (lf 3195139)) (node (lf 123151745499147) (lf 118759604600920) (lf 123151745499147) (lf 123151745499147))) (node (node (lf 95119232770189) (lf 963870387358842934) (lf 95119232770189) (lf 95119232770189)) (node (lf 136903762043093) (lf 9150621005030519259220) (lf 136903762043093) (lf 136903762043093)) (node (lf 3391797) (lf 7674476113383164837896) (lf 3391797) (lf 3391797)) (lf 100061598367768)) (node (node (lf 136352328261814) (lf 954868686333313078) (lf 136352328261814) (lf 136352328261814)) (node (lf 13208400242012121219142) (lf 1130494775062216712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424615) (lf 7969930265536739541004) (lf 3424615) (lf 3424615)) (lf 125351439925272)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131951865233448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 16712081637) (lf 1130534357481406472) (lf 16712081637) (lf 16712081637)) (node (lf 3408249) (lf 7231871355800711905300) (lf 3408249) (lf 3408249))) (node (node (lf 3288473609) (lf 1117010365802020950) (lf 3288473609) (lf 3288473609)) (node (lf 44535388872717) (lf 131953878499418) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 138004682096666) (lf 1859763) (lf 1859763)) (node (lf 954863182198259723) (lf 909817290991157284) (lf 954863182198259723) (lf 954863182198259723))) (node (node (lf 1351717) (lf 1008918473160097832) (lf 1351717) (lf 1351717)) (node (lf 1531272257522515988) (lf 8486466156383682871372) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260685) (lf 138002669437008) (lf 3260685) (lf 3260685)) (lf 131948912394247)) (node (node (lf 7449468967) (lf 12886311002) (lf 7449468967) (lf 7449468967)) (node (lf 14832803997) (lf 9150621006130030886998) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 7305658325498614562824) (lf 3260743) (lf 3260743)) (lf 117660629778456))) (node (node (node (lf 4630683653) (lf 954863187030343734) (lf 4630683653) (lf 4630683653)) (node (lf 14295801989) (lf 8412724203990356328502) (lf 14295801989) (lf 14295801989)) (node (lf 15906480301) (lf 137998105296908) (lf 15906480301) (lf 15906480301)) (node (lf 100059182202891) (lf 7969930269934786052116) (lf 100059182202891) (lf 100059182202891))) (node (node (lf 10182981044251920580612) (lf 126454307045478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 130305886822541) (lf 1008918479602712652) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986667575) (lf 1103475378334548006) (lf 7986667575) (lf 7986667575)) (node (lf 125357211287563) (lf 1071957877524906022) (lf 125357211287563) (lf 125357211287563))) (node (node (lf 88858040197222780681601030) (lf 1026938369496236072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232775720983) (lf 8855473095452583051340) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326231) (lf 1103490773510832196) (lf 3326231) (lf 3326231)) (lf 11543052312)) (node (node (lf 417827) (lf 117659287634006) (lf 417827) (lf 417827)) (node (lf 15101272273) (lf 1117024657037197402) (lf 15101272273) (lf 15101272273)) (node (lf 3359063) (lf 666609712141336588) (lf 3359063) (lf 3359063)) (lf 1117004865827602456))) (node (node (node (lf 581639) (lf 126456320720998) (lf 581639) (lf 581639)) (node (lf 14027382981) (lf 12886425690) (lf 14027382981) (lf 14027382981)) (node (lf 1958118) (lf 16844537878) (lf 1958118) (lf 1958118)) (node (lf 12886179851) (lf 12348538902) (lf 12886179851) (lf 12886179851))) (node (node (lf 48929945346057) (lf 131952938975272) (lf 48929945346057) (lf 48929945346057)) (node (lf 7449862223) (lf 1026938375670366294) (lf 7449862223) (lf 7449862223)) (node (lf 2056379) (lf 137999850127398) (lf 2056379) (lf 2056379)) (node (lf 1026937269984591883) (lf 108863999754302) (lf 1026937269984591883) (lf 1026937269984591883))) (node (node (lf 1400875) (lf 125351439925288) (lf 1400875) (lf 1400875)) (node (lf 48934106603545) (lf 1117009263874228308) (lf 48934106603545) (lf 48934106603545)) (node (lf 3457321) (lf 1130534361910591562) (lf 3457321) (lf 3457321)) (lf 112161729380376)) (node (node (lf 101717107957927) (lf 1117018063457157220) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504007331) (lf 9150666050922397696102) (lf 15504007331) (lf 15504007331)) (node (lf 3440993) (lf 7969732107153134878732) (lf 3440993) (lf 3440993)) (lf 123151745499160))) (node (node (node (lf 112710479093893) (lf 112160655884364) (lf 112710479093893) (lf 112710479093893)) (node (lf 14564335753) (lf 1008922877246570580) (lf 14564335753) (lf 14564335753)) (node (lf 811059) (lf 134704670638102) (lf 811059) (lf 811059)) (node (lf 123151745089543) (lf 6494019616045590200356) (lf 123151745089543) (lf 123151745089543))) (node (node (lf 15033958556) (lf 126456320278568) (lf 15033958556) (lf 15033958556)) (node (lf 5839167571) (lf 125357211336804) (lf 5839167571) (lf 5839167571)) (node (lf 3293443) (lf 1103490772168654896) (lf 3293443) (lf 3293443)) (node (lf 131948912263179) (lf 7674755370644922777670) (lf 131948912263179) (lf 131948912263179))) (node (node (lf 130304007577765) (lf 1035927981396901942) (lf 130304007577765) (lf 130304007577765)) (node (lf 136904298930389) (lf 1026938369496268886) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 6493920521460625080328) (lf 3359031) (lf 3359031)) (lf 100062672109592)) (node (node (lf 137451504287914) (lf 1026926280371372086) (lf 137451504287914) (lf 137451504287914)) (node (lf 16040911075) (lf 134702523547656) (lf 16040911075) (lf 16040911075)) (node (lf 3441003) (lf 792714901499068436) (lf 3441003) (lf 3441003)) (lf 1117019159478976536)))) (node (node (node (node (lf 1335443) (lf 12886311068) (lf 1335443) (lf 1335443)) (node (lf 55531042021443) (lf 8855392018564662329398) (lf 55531042021443) (lf 55531042021443)) (node (lf 136355549855972) (lf 1103472078054785036) (lf 136355549855972) (lf 136355549855972)) (node (lf 3506553) (lf 747678908312502292) (lf 3506553) (lf 3506553))) (node (node (lf 1543675923) (lf 10469851226) (lf 1543675923) (lf 1543675923)) (node (lf 1495239061920055308) (lf 123157785428064) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007269) (lf 134701180764196) (lf 2007269) (lf 2007269)) (node (lf 12886425611) (lf 8781623046772594769956) (lf 12886425611) (lf 12886425611))) (node (node (lf 10773348921001831055364) (lf 1080976068271767592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510330785989) (lf 1035940071327088716) (lf 121510330785989) (lf 121510330785989)) (node (lf 3211535) (lf 134706147819630) (lf 3211535) (lf 3211535)) (lf 100066027552792)) (node (node (lf 62125695639569) (lf 12886311018) (lf 62125695639569) (lf 62125695639569)) (node (lf 6510338139) (lf 1035951066443415642) (lf 6510338139) (lf 6510338139)) (node (lf 3457357) (lf 7305703361494888349704) (lf 3457357) (lf 3457357)) (lf 126456722931736))) (node (node (node (lf 11074084997) (lf 1026920781068402742) (lf 11074084997) (lf 11074084997)) (node (lf 125907840311429) (lf 9150593966940080570422) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584211047) (lf 137998641578004) (lf 7584211047) (lf 7584211047)) (node (lf 112155286503435) (lf 747687700647411734) (lf 112155286503435) (lf 112155286503435))) (node (node (lf 954848892909928580) (lf 136349911810154) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8707854109071898132620) (lf 1080976073640771660) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781975) (lf 134702523793446) (lf 16577781975) (lf 16577781975)) (node (lf 136352327729163) (lf 7969930279830390702118) (lf 136352327729163) (lf 136352327729163))) (node (node (lf 127005875298467) (lf 1117010363385823272) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 963886874530332756) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 1103512763743715396) (lf 3162395) (lf 3162395)) (lf 116553870016536)) (node (node (lf 12282388627) (lf 1080981569856733270) (lf 12282388627) (lf 12282388627)) (node (lf 7181475939) (lf 9150612004428334268512) (lf 7181475939) (lf 7181475939)) (node (lf 3277145) (lf 6272559594774731063308) (lf 3277145) (lf 3277145)) (lf 1026937269984591896))) (node (node (node (lf 9739988966106397196292) (lf 116561118724180) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 14564335815) (lf 12886425706) (lf 14564335815) (lf 14564335815)) (node (lf 202317723713584) (lf 137999849668630) (lf 202317723713584) (lf 202317723713584)) (node (lf 126454307012619) (lf 130854232637462) (lf 126454307012619) (lf 126454307012619))) (node (node (lf 1261056275853246472) (lf 918834384642424872) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 62128917192781) (lf 1117010368217940054) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007261) (lf 1130500274902138922) (lf 2007261) (lf 2007261)) (node (lf 1080980466318344203) (lf 936856486981271620) (lf 1080980466318344203) (lf 1080980466318344203))) (node (node (lf 102815948431523) (lf 1080990361923141672) (lf 102815948431523) (lf 102815948431523)) (node (lf 66526963769429) (lf 8855446078252865290324) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 134704670687320) (lf 3244331) (lf 3244331)) (lf 125355869110296)) (node (node (lf 1107986675685277862) (lf 918836590779400246) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 195719848542244) (lf 1103463281693196296) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375461) (lf 7453250294686092181516) (lf 3375461) (lf 3375461)) (lf 131948912263192))) (node (node (node (lf 112160656171140) (lf 1008922875233304660) (lf 112160656171140) (lf 112160656171140)) (node (lf 1663051) (lf 1117009268303659092) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 137999715434522) (lf 2056437) (lf 2056437)) (node (lf 12886310923) (lf 828759099465662500) (lf 12886310923) (lf 12886310923))) (node (node (lf 2886000675) (lf 112163071557672) (lf 2886000675) (lf 2886000675)) (node (lf 6107619411) (lf 1080990367291932774) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 1103496269726875696) (lf 3514795) (lf 3514795)) (node (lf 1035951066443415559) (lf 1071965570348073030) (lf 1035951066443415559) (lf 1035951066443415559))) (node (node (lf 1062946280693907620) (lf 112162669690956) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232909905995) (lf 1117010363385856086) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244351) (lf 8781316786604770230280) (lf 3244351) (lf 3244351)) (lf 112162668904472)) (node (node (lf 12953518256) (lf 1116998272918945846) (lf 12953518256) (lf 12953518256)) (node (lf 16040911015) (lf 1103489669972656136) (lf 16040911015) (lf 16040911015)) (node (lf 3375473) (lf 81370168868884) (lf 3375473) (lf 3375473)) (lf 11544002600))))) (node (node (node (node (node (lf 286725) (lf 116558702215208) (lf 286725) (lf 286725)) (node (lf 6644359235) (lf 8412634131997808754742) (lf 6644359235) (lf 6644359235)) (node (lf 9076870067985174806694) (lf 1103496267042521096) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506545) (lf 6493992585651732906004) (lf 3506545) (lf 3506545))) (node (node (lf 385035) (lf 1117009266290393172) (lf 385035) (lf 385035)) (node (lf 1671371) (lf 117660227289174) (lf 1671371) (lf 1671371)) (node (lf 2023651) (lf 16845832218) (lf 2023651) (lf 2023651)) (node (lf 123156845821963) (lf 101166076117028) (lf 123156845821963) (lf 123156845821963))) (node (node (lf 15235063971) (lf 125357211287592) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 8412670172889455689804) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 1130534360165761072) (lf 3227913) (lf 3227913)) (lf 1117015860944044043)) (node (node (lf 3288719399) (lf 125356809224292) (lf 3288719399) (lf 3288719399)) (node (lf 1558297154224209946) (lf 9150593984532266614870) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178821) (lf 891787497707847688) (lf 3178821) (lf 3178821)) (lf 125356808634392))) (node (node (node (lf 872488965) (lf 126455381196902) (lf 872488965) (lf 872488965)) (node (lf 11953940561512599404548) (lf 8486466144289054965814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545428901930) (lf 134702523580428) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3383707) (lf 891813891221798932) (lf 3383707) (lf 3383707))) (node (node (lf 115460667506835) (lf 123155772162144) (lf 115460667506835) (lf 115460667506835)) (node (lf 112713566560397) (lf 126456320311398) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 1130514568150859812) (lf 8121147479) (lf 8121147479)) (node (lf 12483117067) (lf 101166210334758) (lf 12483117067) (lf 12483117067))) (node (node (lf 125355399856260) (lf 1026937269984591912) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002018649834406036) (lf 1008918473831350348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178773) (lf 138001997414462) (lf 3178773) (lf 3178773)) (lf 10469720088)) (node (node (lf 132504104607917) (lf 963886880033259604) (lf 132504104607917) (lf 132504104607917)) (node (lf 12913153249393756520526) (lf 125351439925338) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3342673) (lf 1071957875511640072) (lf 3342673) (lf 3342673)) (lf 963882476215304216))) (node (node (node (lf 11074183301) (lf 12886425756) (lf 11074183301) (lf 11074183301)) (node (lf 12027664488512300269574) (lf 9150620988537844842550) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076833871) (lf 134702523645972) (lf 61030076833871) (lf 61030076833871)) (node (lf 125351036649483) (lf 792724797103849494) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 47832447000599) (lf 112161729380392) (lf 47832447000599) (lf 47832447000599)) (node (lf 6376005711) (lf 1026937276158738516) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161176) (lf 1103490771497566246) (lf 206716307161176) (lf 206716307161176)) (node (lf 112157300195339) (lf 891813893100847152) (lf 112157300195339) (lf 112157300195339))) (node (node (lf 126456052375714) (lf 136347495645224) (lf 126456052375714) (lf 126456052375714)) (node (lf 135254427492562) (lf 8855401042256591503444) (lf 135254427492562) (lf 135254427492562)) (node (lf 3309861) (lf 134703462727750) (lf 3309861) (lf 3309861)) (lf 126450682626072)) (node (node (lf 303125) (lf 11543593050) (lf 303125) (lf 303125)) (node (lf 6913024035) (lf 9150666047623862812768) (lf 6913024035) (lf 6913024035)) (node (lf 3473755) (lf 7305577262904345001996) (lf 3473755) (lf 3473755)) (lf 117653784674328))) (node (node (node (lf 221195) (lf 126456723374182) (lf 221195) (lf 221195)) (node (lf 1630345) (lf 1026932877709574220) (lf 1630345) (lf 1630345)) (node (lf 16175177937) (lf 16844832790) (lf 16175177937) (lf 16175177937)) (node (lf 12885229575) (lf 130849266450454) (lf 12885229575) (lf 12885229575))) (node (node (lf 14832345237) (lf 1080963973643681832) (lf 14832345237) (lf 14832345237)) (node (lf 12396716473473078771728) (lf 131954281152602) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 210014640652350) (lf 1130517867088445482) (lf 210014640652350) (lf 210014640652350)) (node (lf 1080981565829988359) (lf 936859785516154954) (lf 1080981565829988359) (lf 1080981565829988359))) (node (node (lf 97318390292645) (lf 105565331488822) (lf 97318390292645) (lf 97318390292645)) (node (lf 12691900407449987498008) (lf 9150611997831264501844) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3309873) (lf 138004682096734) (lf 3309873) (lf 3309873)) (lf 918834384642424856)) (node (node (lf 136352328261814) (lf 102266796064822) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 1103472077786349576) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 936849886958714892) (lf 3539301) (lf 3539301)) (lf 1080987063388209176)))) (node (node (node (node (lf 286739) (lf 125354795368488) (lf 286739) (lf 286739)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 16712081639) (lf 134699301978120) (lf 16712081639) (lf 16712081639)) (node (lf 3506547) (lf 8781388850795878055956) (lf 3506547) (lf 3506547))) (node (node (lf 1140957193) (lf 1035945572509204566) (lf 1140957193) (lf 1140957193)) (node (lf 44535388921925) (lf 125356808634458) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056403) (lf 138002668584986) (lf 2056403) (lf 2056403)) (node (lf 136350985551883) (lf 972867685371592740) (lf 136350985551883) (lf 136350985551883))) (node (node (lf 12013887651) (lf 954875276826345512) (lf 12013887651) (lf 12013887651)) (node (lf 46734814781461) (lf 9150539935839179931724) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 134703463465030) (lf 3178765) (lf 3178765)) (lf 126450951569419)) (node (node (lf 4228243499) (lf 136351925502072) (lf 4228243499) (lf 4228243499)) (node (lf 15101305037) (lf 9150611998930776129622) (lf 15101305037) (lf 15101305037)) (node (lf 3162439) (lf 7969732104954111623176) (lf 3162439) (lf 3162439)) (lf 136351925075992))) (node (node (node (lf 1409392645) (lf 102266796474422) (lf 1409392645) (lf 1409392645)) (node (lf 14295867589) (lf 1026920777310224438) (lf 14295867589) (lf 14295867589)) (node (lf 16175177901) (lf 1130512367516958732) (lf 16175177901) (lf 16175177901)) (node (lf 3506559) (lf 1071957876316946452) (lf 3506559) (lf 3506559))) (node (node (lf 1677893637) (lf 125354795417700) (lf 1677893637) (lf 1677893637)) (node (lf 121510062301325) (lf 1117024661466447984) (lf 121510062301325) (lf 121510062301325)) (node (lf 974903) (lf 137999715909668) (lf 974903) (lf 974903)) (node (lf 12885639179) (lf 936849888703545382) (lf 12885639179) (lf 12885639179))) (node (node (lf 56628540153895) (lf 1117009263874179112) (lf 56628540153895) (lf 56628540153895)) (node (lf 1761367) (lf 1026932872340865100) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 138003205521470) (lf 3227927) (lf 3227927)) (lf 10469851160)) (node (node (lf 131954281685164) (lf 116559776137300) (lf 131954281685164) (lf 131954281685164)) (node (lf 193520556818520) (lf 1080990361923141722) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473749) (lf 972852292611670024) (lf 3473749) (lf 3473749)) (lf 1035940071326973976))) (node (node (node (lf 73735) (lf 12483526746) (lf 73735) (lf 73735)) (node (lf 98531217821735768159698950) (lf 112163072458828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16108085478) (lf 1103500665894404116) (lf 16108085478) (lf 16108085478)) (node (lf 10469310471) (lf 972870983906312214) (lf 10469310471) (lf 10469310471))) (node (node (lf 10256777044238822162438) (lf 123156845821992) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 7449731147) (lf 1117009268706312276) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 1103496269055787046) (lf 16712130745) (lf 16712130745)) (node (lf 116554273030155) (lf 1071957878195994672) (lf 116554273030155) (lf 116554273030155))) (node (node (lf 26940786647049) (lf 1080987063388209192) (lf 26940786647049) (lf 26940786647049)) (node (lf 1777753) (lf 1035944469373599828) (lf 1777753) (lf 1777753)) (node (lf 3309863) (lf 1103496271471706186) (lf 3309863) (lf 3309863)) (lf 100067101294616)) (node (node (lf 11437512784544503578662) (lf 1117015864433901664) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789635) (lf 9150666049822886068324) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 8781316788803793485836) (lf 3342687) (lf 3342687)) (lf 117654858416152))) (node (node (node (lf 1206973497100812292) (lf 954875281658249292) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 14564237449) (lf 1117004870257147980) (lf 14564237449) (lf 14564237449)) (node (lf 974931) (lf 138001997414422) (lf 974931) (lf 974931)) (node (lf 116553870016519) (lf 828753601907441700) (lf 116553870016519) (lf 116553870016519))) (node (node (lf 1581213) (lf 117660227125288) (lf 1581213) (lf 1581213)) (node (lf 16175079633) (lf 123158188081248) (lf 16175079633) (lf 16175079633)) (node (lf 3227907) (lf 134701986070576) (lf 3227907) (lf 3227907)) (node (lf 125351037190155) (lf 1071975470918910040) (lf 125351037190155) (lf 125351037190155))) (node (node (lf 130303739125925) (lf 100067101589558) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101272279) (lf 1080980466318524500) (lf 15101272279) (lf 15101272279)) (node (lf 3473717) (lf 666607513386516488) (lf 3473717) (lf 3473717)) (lf 1008906378532012056)) (node (node (lf 16644571321) (lf 963875885588070454) (lf 16644571321) (lf 16644571321)) (node (lf 13208400242012121219110) (lf 1103475376321282056) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457383) (lf 738671705165316116) (lf 3457383) (lf 3457383)) (lf 1080989262411497496)))) (node (node (node (node (lf 1204357) (lf 136349911810088) (lf 1204357) (lf 1204357)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 1974501) (lf 134699569823756) (lf 1974501) (lf 1974501)) (node (lf 3424633) (lf 7305658332095684329492) (lf 3424633) (lf 3424633))) (node (node (lf 5435957257) (lf 123155772080218) (lf 5435957257) (lf 5435957257)) (node (lf 1495239061920104516) (lf 136351925076058) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1728691) (lf 1103473179177041956) (lf 1728691) (lf 1728691)) (node (lf 100061598367751) (lf 7969930278730879074340) (lf 100061598367751) (lf 100061598367751))) (node (node (lf 6778298403) (lf 1026932871938015272) (lf 6778298403) (lf 6778298403)) (node (lf 1531270608053633044) (lf 9150548943038434689100) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293453) (lf 134704671424600) (lf 3293453) (lf 3293453)) (lf 131948912394251)) (node (node (lf 7449600047) (lf 123158188621920) (lf 7449600047) (lf 7449600047)) (node (lf 14832738461) (lf 1117010363385987158) (lf 14832738461) (lf 14832738461)) (node (lf 3293511) (lf 7969741112153366380552) (lf 3293511) (lf 3293511)) (lf 12885639192))) (node (node (node (lf 4630814725) (lf 963870386285101110) (lf 4630814725) (lf 4630814725)) (node (lf 15369543813) (lf 8486511180285328752694) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 1103512759985618956) (lf 1957999) (lf 1957999)) (node (lf 12482445319) (lf 972858889681436692) (lf 12482445319) (lf 12482445319))) (node (node (lf 117108525670547) (lf 1080990364876013670) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707854109071898132676) (lf 1026932878112227404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712130791) (lf 1130496976098770982) (lf 16712130791) (lf 16712130791)) (node (lf 126456722931723) (lf 7674728331454972461094) (lf 126456722931723) (lf 126456722931723))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426915254343) (lf 1080976068272013388) (lf 65426915254343) (lf 65426915254343)) (node (lf 3408153) (lf 1103496271069052996) (lf 3408153) (lf 3408153)) (lf 12482576408)) (node (node (lf 417811) (lf 1008923975818674262) (lf 417811) (lf 417811)) (node (lf 123709823844560) (lf 8486529217773582450784) (lf 123709823844560) (lf 123709823844560)) (node (lf 3424599) (lf 666609712409772044) (lf 3424599) (lf 3424599)) (lf 963886874261880856))) (node (node (node (lf 1122313) (lf 12483526762) (lf 1122313) (lf 1122313)) (node (lf 14564253893) (lf 123158188736608) (lf 14564253893) (lf 14564253893)) (node (lf 1974385) (lf 134701180551190) (lf 1974385) (lf 1974385)) (node (lf 10469720075) (lf 114361557975062) (lf 10469720075) (lf 10469720075))) (node (node (lf 48929945329673) (lf 136350985551912) (lf 48929945329673) (lf 48929945329673)) (node (lf 1712209) (lf 1035945574925123670) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 1103512761730449446) (lf 2056429) (lf 2056429)) (node (lf 1035944469373550603) (lf 118759604551742) (lf 1035944469373550603) (lf 1035944469373550603))) (node (node (lf 1342097980609806346) (lf 1080989262411497512) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 66526963769431) (lf 8412724220483030745172) (lf 66526963769431) (lf 66526963769431)) (node (lf 3522857) (lf 138002668699728) (lf 3522857) (lf 3522857)) (lf 116559775957016)) (node (node (lf 101167352135846) (lf 126455380787302) (lf 101167352135846) (lf 101167352135846)) (node (lf 1035953273856082082) (lf 1117024657037197418) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473761) (lf 738667311011233804) (lf 3473761) (lf 3473761)) (lf 125351037190168))) (node (node (node (lf 112711552835717) (lf 1117004868243882060) (lf 112711552835717) (lf 112711552835717)) (node (lf 1712265) (lf 1035944475010842708) (lf 1712265) (lf 1712265)) (node (lf 679987) (lf 138003205521430) (lf 679987) (lf 679987)) (node (lf 131948911853575) (lf 765702100767555620) (lf 131948911853575) (lf 131948911853575))) (node (node (lf 1335331) (lf 12483117096) (lf 1335331) (lf 1335331)) (node (lf 6107603027) (lf 1080989267780304996) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 1130512369932877872) (lf 3318163) (lf 3318163)) (node (lf 136347495645195) (lf 909835982688829510) (lf 136347495645195) (lf 136347495645195))) (node (node (lf 130304007577741) (lf 1080963977670688822) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885013) (lf 1035945568885227606) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 828743704423596040) (lf 3408183) (lf 3408183)) (lf 1080963973643681816)) (node (node (lf 4228309039) (lf 1035933479626129462) (lf 4228309039) (lf 4228309039)) (node (lf 15504007367) (lf 138001058430984) (lf 15504007367) (lf 15504007367)) (node (lf 3457387) (lf 101165002047508) (lf 3457387) (lf 3457387)) (lf 131948912394264)))) (node (node (node (node (lf 1597587) (lf 112161730035788) (lf 1597587) (lf 1597587)) (node (lf 55531042086981) (lf 9150539923744552026166) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076604459) (lf 1103473177566429196) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 7969759133148945661972) (lf 3187075) (lf 3187075))) (node (node (lf 1812111379) (lf 131951865233498) (lf 1812111379) (lf 1812111379)) (node (lf 114912724082885) (lf 1080987068354396256) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007253) (lf 137999715647524) (lf 2007253) (lf 2007253)) (node (lf 116560715481099) (lf 828755801064947750) (lf 116560715481099) (lf 116560715481099))) (node (node (lf 125905692565667) (lf 1117004865827602472) (lf 125905692565667) (lf 125905692565667)) (node (lf 117112149942421) (lf 112157300310092) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244303) (lf 138004682702958) (lf 3244303) (lf 3244303)) (lf 12483526680)) (node (node (lf 1369121227842846736) (lf 131954281644144) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6510338135) (lf 123152416637018) (lf 6510338135) (lf 6510338135)) (node (lf 3490125) (lf 7969786148149640167432) (lf 3490125) (lf 3490125)) (lf 12885770264))) (node (node (node (lf 13221568645) (lf 1035927980323160118) (lf 13221568645) (lf 13221568645)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856897103) (lf 137998641610772) (lf 62129856897103) (lf 62129856897103)) (node (lf 116553869885451) (lf 792723697592205334) (lf 116553869885451) (lf 116553869885451))) (node (node (lf 116558702747794) (lf 1117024659453182064) (lf 116558702747794) (lf 116558702747794)) (node (lf 8707854107422429315212) (lf 1117004870659801164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577781943) (lf 138001058676774) (lf 16577781943) (lf 16577781943)) (node (lf 112156226453515) (lf 972868785286086694) (lf 112156226453515) (lf 112156226453515))) (node (node (lf 12215181474) (lf 123151745499176) (lf 12215181474) (lf 12215181474)) (node (lf 103367511432038939215151174) (lf 8265105231896812109908) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195163) (lf 1130514570432561222) (lf 3195163) (lf 3195163)) (lf 117653515862040)) (node (node (lf 12550824099) (lf 1117010366875762774) (lf 12550824099) (lf 12550824099)) (node (lf 6778806339) (lf 1035951066711900256) (lf 6778806339) (lf 6778806339)) (node (lf 3342681) (lf 6493920523659648335884) (lf 3342681) (lf 3342681)) (lf 1035944469373550616))) (node (node (node (lf 9740061023700435124228) (lf 117660630351958) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1712327) (lf 131954281758832) (lf 1712327) (lf 1712327)) (node (lf 202317723467824) (lf 138000118136854) (lf 202317723467824) (lf 202317723467824)) (node (lf 10469851147) (lf 972888576092618774) (lf 10469851147) (lf 10469851147))) (node (node (lf 155032951603210) (lf 963870381587218472) (lf 155032951603210) (lf 155032951603210)) (node (lf 62127843418129) (lf 123158187999322) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941725) (lf 134702523826218) (lf 1941725) (lf 1941725)) (node (lf 1117009263874179083) (lf 936857586492899398) (lf 1117009263874179083) (lf 1117009263874179083))) (node (node (lf 11544125602) (lf 131948912394280) (lf 11544125602) (lf 11544125602)) (node (lf 53332287332377) (lf 9150593983432754987092) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 138003205570648) (lf 3309867) (lf 3309867)) (lf 131952938975256)) (node (node (lf 135252279746726) (lf 963872587053187126) (lf 135252279746726) (lf 135252279746726)) (node (lf 1603336999258325028) (lf 1130484879457419272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 7453277316283856453644) (lf 3391845) (lf 3391845)) (lf 136347495645208))) (node (node (node (lf 112161729912964) (lf 1026937273742819412) (lf 112161729912964) (lf 112161729912964)) (node (lf 58829979623499) (lf 117660227158102) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 137999849668634) (lf 2007267) (lf 2007267)) (node (lf 112161729380363) (lf 792723698531827748) (lf 112161729380363) (lf 112161729380363))) (node (node (lf 6644097059) (lf 116561118134312) (lf 6644097059) (lf 6644097059)) (node (lf 5839151171) (lf 1117019164310962278) (lf 5839151171) (lf 5839151171)) (node (lf 3547567) (lf 1103500667773452336) (lf 3547567) (lf 3547567)) (node (lf 1035951066443415563) (lf 936859779476357194) (lf 1035951066443415563) (lf 1035951066443415563))) (node (node (lf 1062946280693907596) (lf 116560716202068) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232909840411) (lf 8412724221582542372950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277119) (lf 738665108095549448) (lf 3277119) (lf 3277119)) (lf 116560715481112)) (node (node (lf 1597507) (lf 7822338321638029361206) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1103490769484300296) (lf 15503777959) (lf 15503777959)) (node (lf 3408241) (lf 1071938082556788756) (lf 3408241) (lf 3408241)) (lf 100066027552808))))) (node (node (node (node (node (lf 548869) (lf 117658213859368) (lf 548869) (lf 548869)) (node (lf 6644392003) (lf 8486421108292781178934) (lf 6644392003) (lf 6644392003)) (node (lf 16175128805) (lf 1130517864806744072) (lf 16175128805) (lf 16175128805)) (node (lf 3359091) (lf 738671706910261268) (lf 3359091) (lf 3359091))) (node (node (lf 647179) (lf 117658213892182) (lf 647179) (lf 647179)) (node (lf 13691871426) (lf 1080981570796257366) (lf 13691871426) (lf 13691871426)) (node (lf 2023635) (lf 16844832794) (lf 2023635) (lf 2023635)) (node (lf 125355869110283) (lf 936849888569327652) (lf 125355869110283) (lf 125355869110283))) (node (node (lf 11476983971) (lf 126456722931752) (lf 11476983971) (lf 11476983971)) (node (lf 963886882651390098) (lf 8486457149184428113996) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260681) (lf 16443179070) (lf 3260681) (lf 3260681)) (lf 1035953265466703883)) (node (node (lf 4228259887) (lf 126456320852070) (lf 4228259887) (lf 4228259887)) (node (lf 1558295504352788506) (lf 8486529212276024311894) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195205) (lf 1071931485487022088) (lf 3195205) (lf 3195205)) (lf 126456320278552))) (node (node (node (lf 1409359877) (lf 11544002666) (lf 1409359877) (lf 1409359877)) (node (lf 14295802051) (lf 8855401025763917086774) (lf 14295802051) (lf 14295802051)) (node (lf 1630361895557480490) (lf 134699570151436) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408255) (lf 936849887495585812) (lf 3408255) (lf 3408255))) (node (node (lf 1220629) (lf 1080987066341130336) (lf 1220629) (lf 1220629)) (node (lf 121509793849485) (lf 1080990366889279590) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147447) (lf 1103496268921569316) (lf 8121147447) (lf 8121147447)) (node (lf 116561118134279) (lf 882806693175001126) (lf 116561118134279) (lf 116561118134279))) (node (node (lf 1026915284114751620) (lf 1035944469373550632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9002984002601856041108) (lf 8855446073854818779212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195157) (lf 138002265882686) (lf 3195157) (lf 3195157)) (lf 123155772080152)) (node (node (lf 12886352044) (lf 116559776006228) (lf 12886352044) (lf 12886352044)) (node (lf 1843297) (lf 1080989262411497562) (lf 1843297) (lf 1843297)) (node (lf 3375445) (lf 972852292208803848) (lf 3375445) (lf 3375445)) (lf 112156226453528))) (node (node (node (lf 13221666949) (lf 112162669559884) (lf 13221666949) (lf 13221666949)) (node (lf 12027736546106338197510) (lf 1080963973644107830) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076833839) (lf 138001058529300) (lf 61030076833839) (lf 61030076833839)) (node (lf 126450682494987) (lf 101166210138134) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 10256632912558071889926) (lf 116559775957032) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 7449747535) (lf 1035944475413495892) (lf 7449747535) (lf 7449747535)) (node (lf 25233924214) (lf 1130512369261789222) (lf 25233924214) (lf 25233924214)) (node (lf 1080976068271767563) (lf 936849889374634032) (lf 1080976068271767563) (lf 1080976068271767563))) (node (node (lf 26940786663461) (lf 1026943867054456872) (lf 26940786663461) (lf 26940786663461)) (node (lf 1108004270019068102) (lf 9150548947436481200212) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162407) (lf 138001997611078) (lf 3162407) (lf 3162407)) (lf 7113867288)) (node (node (lf 169328146415636) (lf 136350985551962) (lf 169328146415636) (lf 169328146415636)) (node (lf 7181459523) (lf 1035953265735155812) (lf 7181459523) (lf 7181459523)) (node (lf 3490139) (lf 7674512144379207122956) (lf 3490139) (lf 3490139)) (lf 1008923970718318616))) (node (node (node (lf 352267) (lf 12886179946) (lf 352267) (lf 352267)) (node (lf 1712325) (lf 1035940076964331596) (lf 1712325) (lf 1712325)) (node (lf 16174948529) (lf 134703328296982) (lf 16174948529) (lf 16174948529)) (node (lf 12885229579) (lf 972867685371379738) (lf 12885229579) (lf 12885229579))) (node (node (lf 14832345229) (lf 12886425640) (lf 14832345229) (lf 14832345229)) (node (lf 15101206733) (lf 136352327729242) (lf 15101206733) (lf 15101206733)) (node (lf 3162371) (lf 138000118562858) (lf 3162371) (lf 3162371)) (node (lf 1080981565829988363) (lf 972891881070067792) (lf 1080981565829988363) (lf 1080981565829988363))) (node (node (lf 97318390292621) (lf 918834391085056054) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622509781) (lf 1035944469642133588) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326257) (lf 5460866824533992112136) (lf 3326257) (lf 3326257)) (lf 954863182198259736)) (node (node (lf 136352328261814) (lf 1080966177365033014) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808365639) (lf 1130493675550572552) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359079) (lf 7969903243938975268876) (lf 3359079) (lf 3359079)) (lf 1117015860944044056)))) (node (node (node (node (lf 548883) (lf 126454307012648) (lf 548883) (lf 548883)) (node (lf 14161600707) (lf 7896161326730020814902) (lf 14161600707) (lf 14161600707)) (node (lf 1974503) (lf 137997836861448) (lf 1974503) (lf 1974503)) (node (lf 3252619) (lf 6494001592850987663380) (lf 3252619) (lf 3252619))) (node (node (lf 3288473613) (lf 117658214023254) (lf 3288473613) (lf 3288473613)) (node (lf 44535388921869) (lf 126456320278618) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 138003205521434) (lf 2056371) (lf 2056371)) (node (lf 105565330522123) (lf 882795693226885156) (lf 105565330522123) (lf 105565330522123))) (node (node (lf 15235113123) (lf 963882476215304232) (lf 15235113123) (lf 15235113123)) (node (lf 48933972254741) (lf 8265105227498765598796) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195149) (lf 134703731900490) (lf 3195149) (lf 3195149)) (lf 1080990361923141643)) (node (node (lf 7449468971) (lf 116561118855252) (lf 7449468971) (lf 7449468971)) (node (lf 15101304989) (lf 1035945569153761366) (lf 15101304989) (lf 15101304989)) (node (lf 3211591) (lf 738665111987978248) (lf 3211591) (lf 3211591)) (lf 112163071557656))) (node (node (node (lf 2483134469) (lf 105565331357750) (lf 2483134469) (lf 2483134469)) (node (lf 15369609413) (lf 1080963973643976758) (lf 15369609413) (lf 15369609413)) (node (lf 15906676941) (lf 1130514566540247052) (lf 15906676941) (lf 15906676941)) (node (lf 10469179403) (lf 891794096388620308) (lf 10469179403) (lf 10469179403))) (node (node (lf 5704458261) (lf 1080989265364385892) (lf 5704458261) (lf 5704458261)) (node (lf 130306155323533) (lf 963882483328925772) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986798679) (lf 1103512761596231716) (lf 7986798679) (lf 7986798679)) (node (lf 123158187999243) (lf 972878685722574886) (lf 123158187999243) (lf 123158187999243))) (node (node (lf 56628540137507) (lf 117653784674344) (lf 56628540137507) (lf 56628540137507)) (node (lf 48934106587207) (lf 8855464088253328293964) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277079) (lf 16845094974) (lf 3277079) (lf 3277079)) (lf 131951865233432)) (node (node (lf 1466419) (lf 1080980470345105492) (lf 1466419) (lf 1466419)) (node (lf 193520556769360) (lf 131948912394330) (lf 193520556769360) (lf 193520556769360)) (node (lf 3490133) (lf 8781623031379431981064) (lf 3490133) (lf 3490133)) (lf 112157300195352))) (node (node (node (lf 188423) (lf 123157785837664) (lf 188423) (lf 188423)) (node (lf 15503909063) (lf 116561118969940) (lf 15503909063) (lf 15503909063)) (node (lf 1966319) (lf 134700107284500) (lf 1966319) (lf 1966319)) (node (lf 10469310475) (lf 101166881308694) (lf 10469310475) (lf 10469310475))) (node (node (lf 13745439023113) (lf 125355869110312) (lf 13745439023113) (lf 13745439023113)) (node (lf 6375989319) (lf 117660629811286) (lf 6375989319) (lf 6375989319)) (node (lf 16711884985) (lf 1103500667102363686) (lf 16711884985) (lf 16711884985)) (node (lf 1008922871206674439) (lf 972874282844225584) (lf 1008922871206674439) (lf 1008922871206674439))) (node (node (lf 1333091880732508196) (lf 1117015860944044072) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 53332287348821) (lf 116555346821204) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326247) (lf 138002266046538) (lf 3326247) (lf 3326247)) (lf 12483657752)) (node (node (lf 11437512784544503578646) (lf 125355869159524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789603) (lf 1080990361923174502) (lf 15369789603) (lf 15369789603)) (node (lf 3375457) (lf 909804095509053452) (lf 3375457) (lf 3375457)) (lf 1080981565829988376))) (node (node (node (lf 9887797105876965343236) (lf 1026932875696308300) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1613961) (lf 963886880972783700) (lf 1613961) (lf 1613961)) (node (lf 974899) (lf 138002265882646) (lf 974899) (lf 974899)) (node (lf 117653515862023) (lf 7305658340891777351716) (lf 117653515862023) (lf 117653515862023))) (node (node (lf 1843393) (lf 123157785346088) (lf 1843393) (lf 1843393)) (node (lf 131956429430988) (lf 1080987068757049440) (lf 131956429430988) (lf 131956429430988)) (node (lf 3252619) (lf 138000520953904) (lf 3252619) (lf 3252619)) (node (lf 126450683035659) (lf 130854232637534) (lf 126450683035659) (lf 126450683035659))) (node (node (lf 130303739125901) (lf 1008906383632629814) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711885015) (lf 1117009263874359380) (lf 16711885015) (lf 16711885015)) (node (lf 3506485) (lf 6051198663690790535176) (lf 3506485) (lf 3506485)) (lf 1026920777309929496)) (node (node (lf 16778748082) (lf 105565330817078) (lf 16778748082) (lf 16778748082)) (node (lf 13208400238163494748198) (lf 1103478674856214536) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359083) (lf 747678904554274836) (lf 3359083) (lf 3359083)) (lf 126450951569432)))) (node (node (node (node (lf 1335429) (lf 100067102130230) (lf 1335429) (lf 1335429)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 137998104707084) (lf 2040037) (lf 2040037)) (node (lf 3449251) (lf 7674593213570546450452) (lf 3449251) (lf 3449251))) (node (node (lf 5436219409) (lf 125354795368538) (lf 5436219409) (lf 5436219409)) (node (lf 1495239061920104460) (lf 1026943872825852000) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9224480056518695862450) (lf 1103478676735262756) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100061598367755) (lf 936838888755429412) (lf 100061598367755) (lf 100061598367755))) (node (node (lf 6778331173) (lf 1035940071326973992) (lf 6778331173) (lf 6778331173)) (node (lf 1531272257522401300) (lf 1008918473160212556) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326221) (lf 16443179102) (lf 3326221) (lf 3326221)) (lf 10469310488)) (node (node (lf 1450033) (lf 125357211877476) (lf 1450033) (lf 1450033)) (node (lf 1008927826794610844) (lf 9150666042126304673878) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3342663) (lf 7453250292487068925960) (lf 3342663) (lf 3342663)) (lf 123158187999256))) (node (node (node (lf 9463472261) (lf 100066027847734) (lf 9463472261) (lf 9463472261)) (node (lf 125908377247941) (lf 1008906379203444790) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929895) (lf 1130534357749841932) (lf 62129856929895) (lf 62129856929895)) (node (lf 12482445323) (lf 8781623037976501747732) (lf 12482445323) (lf 12482445323))) (node (node (lf 117108525670533) (lf 1117019161895043174) (lf 117108525670533) (lf 117108525670533)) (node (lf 8117504253868195217548) (lf 1035940077366984780) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712130775) (lf 1103478676869480486) (lf 16712130775) (lf 16712130775)) (node (lf 12885770251) (lf 7969876236634862157862) (lf 12885770251) (lf 12885770251))) (node (node (lf 88859811120682653817520134) (lf 117654858416168) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48934106488855) (lf 1117004865827848268) (lf 48934106488855) (lf 48934106488855)) (node (lf 3490073) (lf 1103500669115629636) (lf 3490073) (lf 3490073)) (lf 12885229592)) (node (node (lf 12550856883) (lf 1026938374328189014) (lf 12550856883) (lf 12550856883)) (node (lf 1859683) (lf 1026943867457142880) (lf 1859683) (lf 1859683)) (node (lf 3490135) (lf 6051198665889813790732) (lf 3490135) (lf 3490135)) (lf 116554273030168))) (node (node (node (lf 22541666230281) (lf 131953878859888) (lf 22541666230281) (lf 22541666230281)) (node (lf 1630405) (lf 125357211992164) (lf 1630405) (lf 1630405)) (node (lf 62129856716849) (lf 137999715434518) (lf 62129856716849) (lf 62129856716849)) (node (lf 125354795368455) (lf 118759604551702) (lf 125354795368455) (lf 125354795368455))) (node (node (lf 1261021641035644936) (lf 102266795638824) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 62127843434573) (lf 117660629942358) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056413) (lf 1130534359494672422) (lf 2056413) (lf 2056413)) (node (lf 116555346771975) (lf 130854232637502) (lf 116555346771975) (lf 116555346771975))) (node (node (lf 10994736874783047434250) (lf 1117018059967332392) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332287348761) (lf 8486511196778003169364) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162411) (lf 1103512764549021776) (lf 3162411) (lf 3162411)) (lf 117659287601176)) (node (node (lf 1107986675685277862) (lf 136350985551978) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 828753600296828940) (lf 3490145) (lf 3490145)) (lf 126450683035672))) (node (node (node (lf 112711552966797) (lf 963886878959517780) (lf 112711552966797) (lf 112711552966797)) (node (lf 1777801) (lf 116560715661396) (lf 1777801) (lf 1777801)) (node (lf 1666396739890462770) (lf 16845094934) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 12483657735) (lf 7453250307880231714852) (lf 12483657735) (lf 12483657735))) (node (node (lf 2617548835) (lf 131953878499368) (lf 2617548835) (lf 2617548835)) (node (lf 5704933443) (lf 1117018064799334500) (lf 5704933443) (lf 5704933443)) (node (lf 3350935) (lf 1103492971191943216) (lf 3350935) (lf 3350935)) (node (lf 1026943867054456839) (lf 8781560015069509140550) (lf 1026943867054456839) (lf 1026943867054456839))) (node (node (lf 130303739076749) (lf 1116992774689718326) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950553) (lf 117654858448982) (lf 16711950553) (lf 16711950553)) (node (lf 3424567) (lf 7674512142180183867400) (lf 3424567) (lf 3424567)) (lf 1116992771199516696)) (node (node (lf 174826577117230) (lf 105565330948150) (lf 174826577117230) (lf 174826577117230)) (node (lf 15504007335) (lf 134699301715976) (lf 15504007335) (lf 15504007335)) (node (lf 3506539) (lf 909808493555531796) (lf 3506539) (lf 3506539)) (lf 136347495776280)))) (node (node (node (node (lf 1597603) (lf 116559776546900) (lf 1597603) (lf 1597603)) (node (lf 55530505150469) (lf 963870381855916086) (lf 55530505150469) (lf 55530505150469)) (node (lf 58830516477995) (lf 1130496974353940492) (lf 58830516477995) (lf 58830516477995)) (node (lf 3219847) (lf 7969786154746709934100) (lf 3219847) (lf 3219847))) (node (node (lf 1812127763) (lf 136349911810138) (lf 1812127763) (lf 1812127763)) (node (lf 121510062301387) (lf 1117015865373425760) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023543) (lf 1103489671851704356) (lf 2023543) (lf 2023543)) (node (lf 12482985995) (lf 828759099599880230) (lf 12482985995) (lf 12482985995))) (node (node (lf 125905692565637) (lf 963886874261880872) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510599237781) (lf 1117004865827717196) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260687) (lf 134703328297022) (lf 3260687) (lf 3260687)) (lf 12886179864)) (node (node (lf 11216124826914795094032) (lf 136352328155256) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510338127) (lf 1080987063388209242) (lf 6510338127) (lf 6510338127)) (node (lf 3178833) (lf 891813890416492552) (lf 3178833) (lf 3178833)) (lf 131954281152536))) (node (node (node (lf 10000375941) (lf 100066027978806) (lf 10000375941) (lf 10000375941)) (node (lf 8412670172895966150788) (lf 8855464076158700388406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211023) (lf 1103472078591655956) (lf 7584211023) (lf 7584211023)) (node (lf 117653515730951) (lf 101166075904022) (lf 117653515730951) (lf 117653515730951))) (node (node (lf 116558232961156) (lf 100067101294632) (lf 116558232961156) (lf 116558232961156)) (node (lf 8707854109071898083468) (lf 963886881375436884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577650871) (lf 134701314981926) (lf 16577650871) (lf 16577650871)) (node (lf 1008918473160097803) (lf 7453277332776530870314) (lf 1008918473160097803) (lf 1008918473160097803))) (node (node (lf 15436406946) (lf 125351037190184) (lf 15436406946) (lf 15436406946)) (node (lf 103367511432038939215151126) (lf 8412679184486756958292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244315) (lf 1103496271203270726) (lf 3244315) (lf 3244315)) (lf 6040125464)) (node (node (lf 12550824083) (lf 123156845822042) (lf 12550824083) (lf 12550824083)) (node (lf 6778806307) (lf 8855473106447699329120) (lf 6778806307) (lf 6778806307)) (node (lf 3359067) (lf 828743704692031500) (lf 3359067) (lf 3359067)) (lf 116555346771992))) (node (node (node (lf 9740061028098481635332) (lf 12886179930) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 14027382921) (lf 136352328269944) (lf 14027382921) (lf 14027382921)) (node (lf 16175194321) (lf 138000520839190) (lf 16175194321) (lf 16175194321)) (node (lf 136349911810059) (lf 972891874627551254) (lf 136349911810059) (lf 136349911810059))) (node (node (lf 155037179535370) (lf 1008906378532012072) (lf 155037179535370) (lf 155037179535370)) (node (lf 62128917192721) (lf 125357211287642) (lf 62128917192721) (lf 62128917192721)) (node (lf 137455329968348) (lf 138000118300714) (lf 137455329968348) (lf 137455329968348)) (node (lf 117653784674315) (lf 972886383511928902) (lf 117653784674315) (lf 117653784674315))) (node (node (lf 12483657899) (lf 136347495776296) (lf 12483657899) (lf 12483657899)) (node (lf 66526426865689) (lf 8486529211176512684116) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 1103512765085892696) (lf 3178801) (lf 3178801)) (lf 136350985551896)) (node (node (lf 135252212596902) (lf 102266795933750) (lf 135252212596902) (lf 135252212596902)) (node (lf 195719848296484) (lf 134699301388296) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 7674638245168773726220) (lf 3424613) (lf 3424613)) (lf 1026943867054456856))) (node (node (node (lf 918828892453707908) (lf 1035944472997576788) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 58829979639883) (lf 1008923976758198358) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 138000118136858) (lf 2007251) (lf 2007251)) (node (lf 116559775956999) (lf 7305703376888051138596) (lf 116559775956999) (lf 116559775956999))) (node (node (lf 11208532131) (lf 117660629778472) (lf 11208532131) (lf 11208532131)) (node (lf 5839151123) (lf 131954281152618) (lf 5839151123) (lf 5839151123)) (node (lf 3383707) (lf 134701986332720) (lf 3383707) (lf 3383707)) (node (lf 123152416636935) (lf 1071975465952723032) (lf 123152416636935) (lf 123152416636935))) (node (node (lf 1062944631225090188) (lf 117660227829846) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 50033349713947) (lf 8486511197877514797142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309887) (lf 747672307484508168) (lf 3309887) (lf 3309887)) (lf 117660227125272)) (node (node (lf 4765294659) (lf 7896125297933001785398) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 1130512367248523272) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441009) (lf 747678904554307604) (lf 3441009) (lf 3441009)) (lf 12483526696))))))
set_option maxRecDepth 524288 in
private def p25430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x113c22a8f7f196a058c0af801f0512332c1be9027034a32e404981871f4d409e2698a529eff334c63e848309a612348138a5306fa0e846658f7f14a1409e660818d204a335c227845519a6331c8138cb903f232f2813cc7d00ca01340498fa6a04b334c2708cc09fbf134c07a80fb1fbd408e026805aa04306340c18ceea03f0b241668d471aca40762018452a0370134015805a9f33065467441459a4e3ca41448d25003e07f419d8f9902893db60e48f6c9f1b0f9409f4059809a01642e5854d026600340028f8c80b30134284853100b140661698f70a02f17e42be501588ce06a27e4d00119be135c26a81ab1fde11842338d31083a349c1428fc90511404e8038c16a0230b2c1678c6f1e5231b229fccef0396317a0d6c08d012a306464681f902e2119c0d6452d8a5a14fa7c7c01301163e3c275500f811614840aa855d8b961572226c461089915ee07d81f70af615fc30785cb0a96148409c808b07ca0b4c2298f70a003040480045898c1e1622806c125201704040be500988c20d222cbc5810b2d401e269816702bd4016020816b02020482801c51b01154006269816502c13ffe026808d00da016c7fec5050a21031e04f80c69ff70bec1cc83829ff30bd41884ff780ce05527f0c4d509a6323e0b1817e987b1184227447b991e30f423d8fd717c511ee7f0847b1902321c0a58c7d1fb63fc61fd845288f73fc423d848f090607e40ec4ff58b4a160428b4ff19fe2321a7f9c55d0b9614527f8c1ab08c23f6a7f7c171034d3f060b88fc09fdb00ec0304feb8a8e0182647cfeb17c63fb462980d104ee323a7f6c4d30f113fae2698789019e314a7f4c72d015e22027f3c55d0026172c27945538c06154a23dc47b18a53d86231844e9e6b0bd41af8f6089f713ec2d74a859e6a0eb223dc4d313ca321c0e58fdd1fc211ec6428c3d18fa07e46408fd7027a2f8c07f814d18f511ee26989e50f12031454284d708f6123405380af14ee0da419245c18c4217027f2c3ad1e6a132230ac6170c293f8e290808a8b5318842d44fe189a623d27efc16319bd3f762698a5a9fb7324c2708c908a4f149c30f85029fb331fc20e8c8a9e373c6c5f14fd780720182663c2cf0596331a7eac453081e113a0abc15701163e3c2ac45578c3a155a7e9cce31e5233827e8c02500dd3f3e307854a9f9b051c0a58be68a0b183c2824bff98063ca45ff4cc799963ca46634fcb809e022c7d580cc9f93082c15f4c2d9e520a1461682a31a813eb657c843b1f593f1e66583e91a79143e30f850e9f8b3c1c2ed4fc387b63e1623b8f850bb53f0602080789f6b01447da4fa3811601bc28c861d0a19151e26b8037007203aa27bc2cd05a234f227ac597011613dc29144e98a8e153427484f50a0216547d14fbf8a3a022a7d1cfa300b93ef604582470a3a3eee30785909f7315342e585949f6f01440298cc69f6b03ec09a4fb384060cec12647f58fe2110c3fa4fb19e52351a7d7cc891e52322a7d4c09f1f51016602c8003018d3e9e7d3808a8ac3143c30f85609f533ea4045452d8c1e14b27d6caff08862bea7d5c52d0c1e14727d4c51f0a5e031a7d3c5211f4b06842b2c4f50ac93e8e00382469f4301940338c7e9f3f025c0498c069ee7038c7b9452b8c3a14aa2a0c5f90a813e762698f9b820e058a7ccc3e504993e267c485469f2f18742a34f9583023e4e08081629f2318742c644ef8586014c04585190a3a13a4277859f0b220b841cc82449f1f187c28d4f8d818e01647c5c52b1f1318742804f878c3e149a7c2c6250c0d3e0e15182849f0313d42a64f7f9e520d2a7bec03700c13dee3138f798c4217c2094c54d011613d429041238246005c0944f7781f604ca7bac19d0116157c30e85189ee700fc03c4f71859e0b2c7b7cd4b1e52354a7b6ccb10c0303fc09e44f989f218027b5c4a11eba13927b4c019003e04827b3c4d7091a11ec11883229e130b5415a462389423c2227fc62309fe18447b2c4a1098d3d8e31184ff0c22131a2bcc49d045a0e4419144fd89fa15e2085c1090216125a7b0c3130b5e132427dc4fb0c353d767ae86229ebf184c2b5c6210ad53d7627f861109913d6e25c849903c213427acc4a10991174e1d682f30ba63d5e2d583128ae718942b94f5587563d4e2d486210ba13d4617a8312839f03140e74f4f836204b40e6460b8c1611da2d5c6170b5514de27d85369e9b169c2dfc6250b7d3d2e2df86250c213d2623b85c30c2e182a7a3c5a70b6718942d94f4589a607bc0f881bd02b93d0e00d801d07a93d0625983571e7f031419f4f3d872210bc11b82b49e77088c00985850c3a139a2fdc4e308b2188c31285fa9e73131479bc3ab1e6b185430b85d29e670bcc1884f3182063cbe08081f29e5b0e2c0fd80f29e57028405c4281841a0a02794c20d05113c9e05c801b02493c960cf85470c3a157a0f9c4d303e53c8e2c9852f8bf214ba790c103020a125a717ce351bf60cdc7174f1f871a0afa78ec43309bd0d260fc81aa86870d24243834287630ec426f4f1b98060df4607425384a60d0a14ec20b053a0a0278cc433091a11fc78bc39509bd3c5613e84249e27131c1ed8f118c26177631085dc9e1f123423f84331e1b0e3426f4f0b84fa0e1a784c4c709ca1844783c6250c453c16252835909913c0e181830500413c061cc82fb0701) (q (ReplayFast.packedGroup 6 0x3d8423d408380b60254046809302ae134c0418c2d01be03840d681551a9e09346b24155835a037c02d808d012a020c61684d315220554270851c82ab037c269815700b6024c04a808301c231e46ac815514fa0ccc1ce8d6107662a2a0aac15700b6024c04a808301c235640aa8d4a835b055c02d8093012a020c0708f9d18750556241848d04b60d12070c44f203a33d42318d4081bf016c0468095010630b404981570ab2037c6298c5b0106055c02d8093011a025406f8c531f3a14840d684d306fa10746a380e11aba034c3c440e180b6025412d8d5481bf113c80e80e11a81020e02d8095011a055c7ce848309a61234120834b0b1a020c61d851b152229f429e841d02aa037a29ecd65067631e228dc48d090609041a58d2f18ca34c46948c2906763e0c28e8b768107163402d8095011a024c28d815501be0df40418d0082ab05542708c331f0635520aacc371f06356206fcc5b1aa5020e0ab8f9d00b6023404a8155035a027c2c680831f42080c1be8d651866107406f8cad1f8203b47f7451b9a5e34a4614837d0d1d06b662b8c171f0631c20aacce7183e33941be8f8319c503862318c231a023e0c0d640df809a00a407c8fe702b1016e0ab815500b63224794901d08f5016e0aa80e102ae3e747d0804d13ba157c29f808b0a36187c29e80de800f0134003805a987715f466f45238a46022a4eec15501c2055c7ce8fa1009a15642af853f0116146c30f853d13ba30ec7948c57013e037262dc4e11a9d315e63b837d18dd314e6b2837d1edd30ee6a584e11a8d27760ab8f9d1f4205542af804d01c214fc04585190c3a167c227901d08aa118c6a38d4106fa0b8c2c88d3c8abf157c0c6818f1a4a4074698455f9f3a337c670901d0abd14fe4ee90191a8e407c29f49dd889e40742318d47058a35022accd251a5e3ca41be8d268a433f4c1be8ce682ab055c7ce8fa1009a16342908155192631fc4ee818f0115147620e8d2682ab05542c6824102ae3e74241848d1a5e337c698851d18ca0d2c19d8d27083a0df45bb451d82ae3e747d08521009a05542c68d3119be063c28e808a82ab14842c681571f3a3e84026855f0116146c30f853d0ab2277406e857d001a05522bec57d19d12776290858d02ae11ec28ec51d05111646145828488f7055c7ce847b1fb2324a2bec4e119cd157e0c68f988a3b1474307859103fa007c0268f8d048d14862c682d1059e35920a2c5050b4503860708cef01c2055c7f88d0509c23402070c1571fe2055c7ce8fa1009a15ec2af8c871a6234bc2908c650116027c28d81450c3e0df429e80e08abf055c7ce857b1876157c290c2cd0a41157e0ab8f9d0af630ec7d0804d0116146428f861d0bf2157c2be84e103ee072430089dd195930ee0ab8f9d1f4201346b28f710116146428f861d0bf2157c2be81f71eda27760a6819c8a430b4c16885208a7f3ca46a741458a7e022c28e860f0b22349c0a28f290392349419d8fca89ef13dc6a582c91aa5235e28c808a8d1f3e0c693458d9fe2055a2bdd021030e337a2a6c2cb059e3eba2a5cc3d190114fe16582cf1a4e3ca469245219f62353a0d6c37d19f1068e04585190c3a140402e415782ae01342698c5318b631dc03281a3202206b462e8163003e040462b81490a4231e40c9853f0252024c046901318bd14fe241848d07ca0fa4636825104c20d12290c15718a631dc26981ad18ba058c62d810118ae052480881a300ca0134229844f07ca152c094819118c904a60948134835b055c63b901118b6068c6298065009a062c0d68c7908a6113c1f2853f026a15342e585210116152e049809518be118c638453f829630f462f41ad82ae316c0c58c772022314c26981ad18de0df4126c41d152106b60d18c5300ca01347948285051231b4145801d003207f410583e918d200ac123858d0b1e164430e861f0c1e1614275851d0446004c0458309013a023461d8c1701c602ea0d1c4d301ea03ec0b18c5c82af32d40ab81cb091e120c0ef81a309a6235a0d1c1cb032201340a58149034632446428c8118f607e480081ad0d1e15ec63f41a38296072c0d18f7f1a3207e468041a389a627744ef4157996a34bc64380650346052c0a48d0919de07e40ab41a3990e32d47ef848f0906077c697804d1a5a34247e481a31a6230f429f80931e49068e64380651fbe01340c982d3034614fc2a581350a9a172c2908595011609340468d2718520df48038ae3083a337a2a5c3e91a4a3ca4693837d1201068e0c9804d0126022c28c851d0c3a183c2af854b034604d422a843707ca3eb27e4cc8700ca3f7c02681f90a7e024c0c28f251a620b4c7ba4f25830a114c22783e508aa3c9409a4157809a3f7c6778c9d035640047f784611f92337c6148d31031602341698156849b3ca41448d2503fa0cec167824c8c13188430484769a5b3f7c04f8065009a4094099854d0b96148429880c7019a034c19d8d2d1a4a3ca469382cb06fa022c04a839d1a520ecc515502589ae135426981850316064c6778cdf1a62058c803844f003e30a423182891a520aec693828f11b53dfe0328191009a052c0a48d01195a06ac8008fef08c2119c6738c331aca355407d808d058e403a663c59f05c1277624184d3091a0e6c1d089e113ba0db41a24cb599a6331c6608c7d00ca0134269902519ae) (ReplayFast.packedGroup 6 0xac1238621204500de01b807a984710cc15e4bf5812200c45fa4c1f80520172200c401058a0b3c77944019dfa0b0c77a43ff803a0284051825107fe100424b446388c606aa60ccf7301c600fc0ba807b0186305e1c88c13893a137a607cc0f019e035472e4c0f9bee034c71842118726137a107c211041e125a605c5eb0b860e02603c0250526300e8118ffd00dd118623081a897ff0da4180857897f307fc1224bf5852601ba552c3910649119623284de81d303a4156807a91af126426f40cd86760332312c30f0165082610482508c3f05dc26f41279e42049a30ec1ff048d16de2db84768c2f16fc1c040e781ce137a0eec5d7075507560ea848903b9183e7dc824689df0194277460d80c63e8a094c0510251182e04b8aa489eb0b2427a44e980a613a2303c09505c111ee0c8847a8c07018c7ff45f987263cb22fac0451e4d055e16181568bdf018c7e8405d809a017202fc04d00bd037603280dc82670144099424980a60922123c053048d01b6031806c848b014c122424b80a6092a09bc051026d04e60288138826b014409a40cd809e0332064c04f0191032e02780ca80df018c037429585b60a520acc06702b117ae30b860a8bbf185c2f545b58c2e16d22bbc6170aed176630b85de89db183c27645298c1e14a22c1c61d11ad139e30e84e68ae3160c2b845558b06155229cc5830a71175e2ec85d68b8f17642e345b78bb216da2d7c5d90b5d16762ec859c8bdb180c2fa45e78c0617b22cdc6030b35178630185e089e7189427945cd8c4a17ba2e5c6250bcd16062c085cc8b7b16042de45a58b0216922c5c5810b1515162e585448b9317e42e445bb8bf216ea275c61f09d5161e30f858688ef183423b44f38c0e11da009c4f3002513c6278801289db13b400944eb89d6004a273c4e700251566028855897e3011479541ef89a607ba192c49d06490f8e24d83e2865712741954327893a0c9a191c49d06450ca624e832889a3126426841f189a607c25f5c05b17fd2f9e02d8c1297c7016c6074be180b6302a5eec05b180d2f6602d8c0296ef016c5f849e380b62faa4d9c05b17cd19de02d8be08be3016c5ee457f80b62f8a2bec4330569031e02881cb018d153618f80c28a8f172c2bf453b873a26ca28fc2e90569146630e853a84ff016c5fa4161822e3c4a017c27f005e058402d8bf91f3a349c26b84d51fda01840bd80370a8e00f461485191a41058602d8bf91f3a13540b0427f8a3e00bc7ce827f09aa134c7f6806102f6151c40c453f80c2005c4ee451f84fe134c60f851f0a7e294a2a5c0ff13b914fe02d8f1a8a3f00bc4ee80171f3a147c26a89dd01fe05ec07680788a3f13540be851e8a330af4148881c84ff00bc7ce84d50a32307c0b0cfed02c206a4030801704fd1466226802e89ef016c0fc8bf4889b0fec22643b381fe049213fc40f027d0936127834682c33df40bf402f82c2322c034802f190e31f428c8c8100a232442a6805b17c63fb463d81470a7e3df460c4161805e09346938cc11a5e0df4677805b17f23fb464e814702c213540bd88ca82c3134c7f6816100c109367ea802f0a32019402d824d1806332c67c8d4f1fda014480c8ca5028e14fc7be8c2e849b00bc7ea824d076609fc7be84f68a7f023c7ba44f780b6305a1d9c4f70a32019402d8c131aca3fb480c83b31efa30da1d9c08f076513de02d84d317e23fb427b8161802e00dc7f0816089ef016c0308bf0849b3f541268f7d183d093601784f71faa093461d43b399ae32c402881471ee909fe26a84d31f2a057a126c02f0a32019426a84d302fa0ecc04789810cee26241be827f049a334a28fc05b09a63c6c4c044f780b613542698bf11a020df47f6817b1301022e28f808a876713540be84d318660df44c0424d81f6403a017c02f190e3f6c0cb854a805f016c017824d04ca2fe2126c02f00b609341328c02849b123c24181df187a00bc120824d2002401c27b806504ca2dda126c57d049a0eca27bc25f183d0ece26989e513be1074629402f80ca3edc61e84f70766349c6608d311a4a3f7c10183e918ca027c2f8841d19be14fc8008c9d005e004c275861f0b1e3ecc69745f1987a17c41be8d2e8767120c61e848b080a123c26989e3187a134c1d98c1f18762f640b149e39996354c7e381df13c631ba5bbc05b18260b345f5805116ed307e02d8c13182f13846074bd9802e01825bbc05b17d6301c5f38bd9032200bc14780911f4509365bb824d204e13840fc8d1c96ef0df462b81cb19a5278e0e589e28767123c24181df091a0d2c5bb837d076635925bbc4d3204e277c53e81f90f02031463143b3883a0eca552c45705c527761fd813e8af740842bd8cda8d1f119c1a446219f22140227ac04d00d213d40d645f1998234c42458483080a34941f48baa8b3f18242f4424d89a6351c6738d651e5209346a7458d973a0e745bb455f89a62a2c1ce8a7c8ab3062c7bb453f9852401c66f453d81163eac064452192b6110c4ae451d94d2110c533447b80ca11ea28dc5f10c42189c27140598396016228cc187032232e223dc09f03963f2a1d9ccd31aca122c24184d31a8e10141f48aa4835b0b040268203048d055e026824682ab022c28c861d0b3e0b8a070c40f08a5037e269808382c6007c144405b80b6024c04680950106320460c8c8d1f06))) (q (ReplayFast.packedGroup 6 0x3d9282cc06900ce109282bc15119f217742a8505580360054092505381fe0502828c45d181f303c265400581260012274c1ff0491001600284e89fab03ec7ea4d53843a354a827c38b064941363f687b1043a1f02825ccf907b60eec598413381ee06440995049903a208c10e881ea08f0f4c0104f5d89423d7281dc10702b939be737814b207540be3fd8117104515de1c7902e88e710ec27286290aee177c0e6847307d91c461dc8cf908761c4223ec48508fa122c248810b027d1686149803101220b0c0ff85a117f2163c7dd85870b46088c1ae82e08b430a4c018809106a60d5c11185a105c14116032809f1f1d410e1a9835706b22d72306c2c3052600c43064fcb89460ee47e584c6a05740ac2634fdf87d23f7a820c391065140fe23f847906953d767ae84e2825303dc0944df18a9204ca2aecff70aba37c281ec33b019140ee0a48e7ea073124419442b3981e1162158c2b1056540de07b8132a06b10ec1f55033894a1322818cc0f1ec93ed60c58fb4a05f10b426f4129828e04a2816c4c5205713cc30840098b263eec2978fbf00120322814c56d0aa60542813c491090a0d1a02cc19100b140961c88cc085670acc26f50218942138a61dc43300ee0afa542ca85099500462eb83ac800b00440028c3aa03f0ee41ec501d815e0c5a750c3371c7530a60ff8c289cdf39bc0a68ea0a033045c3835013828e05246ce501182960354702500f9b0203446b950078362045c1dc8cf909623e12800c58704453ffe20b81249a0b34142e741dd83ba18b27f9cff31e8139ee0a581491cf53fce2d985ce9e8f0bcc7f88f471e813fc60578c80800f141c2c98007048904a60c2812889d313a409a4fef82c63f9e0db81ee9fc303dc7efc193026934f605f80b90a870e4c1914089848e022409a45138032007c7818326801b082c14140038a260374001800d1a79144e2a185410aba144c7fb800500d901e603c8f1700f934f60c18d3c9fb7085424b4fd9802e02e27eac18b02713f4e2f685c49fa31ca4057887c9f97184c2ee83d89f93134c26f4fc7894613127e1c301097e125a7dcc3750af13ede23981c69ebf0eec1ec446f88de17841ed846b08e6131c7af81c688df15b430c81c708de131a7d9c39b1f6611c4236851b8a3610827d9c39b1a3a3e8a7d8c117038e15b42b785e10b5e0f6c238831287bb11c418683dc9f5f16742f14fad897e0d027d5c43919df0eec67784209f470e6c1c04fa18872354c1dd85db0b9a10827cec437078210827ccc43300ee05f27cac1fb1f1b065c22d4f7f8bb217fa7bbc0a7038d3dc62d38f6f8b660cfa7b6c36f1bf93d8623b8f578b5e0c42796c5af08ed3cae1ca82ba9e4f0dc41914f258bc215b278dc4dd02f93bf625d824c9de70e2c1b38cc09d030eec1ed4e6384fa1082726c35d1ea1073e25981ce9c6f0bcc1a983129c6309f42134e1d986605fa601c025180537f625b84d09bef041c09f410f808601f2086c10d021e125a6f8c06703063f8a6efc0ff027d35960c88fbe9ac3024c04a8e809ab312a42724d559e22131a6a9c3bb07b9353e63684229a97116c607c4f90c3110766078d4b019e0354731841d1c99352e6a580d31be210746fe4d4b9c3a107471b4d479b92034c6d94c37858630dc125452d813a033c2964d41808a02fa69ec06d1fe63fda698c09f01b934be7fe806c8c4b00cc3124527861e149c8114d2d8136027c6da45278a4e02ca157c2af00fa10b4177453d809e14f2296c0dd0a5a0322694c04907c20492693c3d1097a125a03fc3e3085e10c403f45618ac2067a692c4231a43054c0f94d1d8b8e18b42e285ed0872108423584e29a3306dc0f94d098b4e341678384e28ba70d3c1ce85d299f30ee41ed4c8185e60d3c1894c7986620c4a388c3ed0e1f172c2ed470d8bba0f6a383c3b91f851bf61d686ef8bae18b232dc38b09bd030e1c58322817b030c00a80bc8c8f191c32d46d58872139235ac22d0655191e67c870718f21bf41c786470dde1ad4388806500d2019c20c870f0e1a10941dd85f30bee17642e383d918be085c36a8c81064531e603480650dde32942e285ed18f233e635a84170e21191e377834d0d6a1c4467c86fd06e6191c36a8d01815e327267cc34d00ca01a41cd8ca519eb17042e883ac99df0f64674c5d90be5339e2cd829899cb0e6c1d64ce38c263d62670c6131ec9337e2d485dd07b211c4188438987420e2266dc49b09bd32d665a842499af08c4669c301064d332e118832a99830c041924cad846e0f8a35ac65b195a1bf407886b4884b10e42124cb986b63d6265ac5cd0b3132c62e883aa995b32b41b08646995b12840328069098a184c2e08cad070a1bba656c39b0ddd32961cd83849903019403482f119013276032806918be0bd47ab85c28b43161c2d04c938c261322648c0b7065132361e783cd0041322616a83aa990f0d6c1888217057e0b541d74c8580d2019c2124c81870e1bba63ec371076931ee0d2846898f31c34638870698ef01a40318c6898e301a40338c6298df1314636c6150be531a616d829698cb170c30a84c898c70eec2134c5f85ea0e1a090c0150241167e2cf83ec98bb010c03d4c5b850a0a241058f1e98af01140924c538a1e163a61ec095011a024c6ef4c3b848e30de310805c9867126c0924c2f9fc630b62a381f69853) (q (ReplayFast.packedGroup 6 0x12c427950818bc23d7a83fc4a3098d3f6e16a843508d1084e1098fdaa0fb0d441ad8b7ca0f70f042218420a0f3010403d5077832e05ea83acf111eb141ce2d78316a0e3045c4004f33843a3cca0b5c16b03e141be17a887a854f134c0d2817b02fa0a9c30f848103e541b615384de8c8f102c323506b83f2018413f5069872212747e4505b87420e0282cc39d16e540d62f985d91ebd3ece00d816299631704658416b9f6605aa815c1b1038d3ffe11780e89e6b02bc79a4c8786b6321c2654fc383da32627d9c077072a0a24075801d003202fa7b5c0a701d5321e1ca86130c3616a42eb8c869e9709ac1da4f49872a30da0b5c16b010532e61c688d690f70f04251902a8d0f12dc1a045f7862a05d62d785e282d7054c13d84d302d61a1c2fb849b02ea3c3443d888082eb126c2698f491e963dac78684250be6185465c838702ea102c4514cb999722252637c4a318de3e727b5c89b18ee3c344524f4b91763dac78688a89e9322e444e81751e4f102c45a4f0f89fe39da0bac2f5078212a40ba8e1d9e4e17ca6b1c475062517de343816b1e5209ec22781530bee0e340ad84d31e1e137c23c8f4b1f66358c7a4838d1c39358e23c889f0872358c1d0889306da0d027d9c8bd1106054c457889d09420eec17a84270be617ac0d88fef10813d2e4408f0f1176226c17a8f4b1eb2184c2d48fe906253d2e1a683510682223a70ec34d05ce0ed22fbcf4b0bee21ee70e887a8bef17dc454905b114d17de2fb8f6b06b63d267a484249ed70e1c44f45f78bee22ba7a5c8811e9622927a6c613098d3d2e44d8c7711753d262f986151eb13c9e2f58ec3835e07ba760cf791d7f17f422c4e77895210ec2714e218776418a6e8c11719f117de1dd84270bee374444e4e0d99f2116c703c14707d937a66f48b6c8d0f05ac24c84d309be0e34153829f0d0d37a621d8b668d0f0a2400e80190182082c10a844f1e5209ec6f4816507c6056c2088e211eda3fbc34388a11016222441c88a3114e045c255812d0e211a1e73b86871bb6377477746878d0e3afc7068e0709c2382a75fc0af0e5e0e1c3924687838a1a1a73bcfe90d0d3886267806104f137a66f481809c3b21e41c388829bd30a2400c815b1ffd379e21c8443177d377621c844316d1376e1cd839d167537462e38d9785ea3e8a63bc2f51f46128463b4c7f85ea317c7a6831088a70e845bf416b98760a2410a820b02d6059c0b28c7f07c610642294d699ba22f0a229c15b04f63fbc6b4886682d70a24105821509a6365c24d83e302d6376c14f84529bb7119415f4d9782b60a2400c81251b2d37461cd8bb09b2f0604151860a9ad335a40d8882e9ad3218442d885f10d6218c17a84a107763d247d14155812e05526b2c3bb02c1322e00c812498ff0bac62d4c779e96131a61dc1a50512006461d8181186e0a7c0d2815b08a6049261bc4d3186d30ee26982a7186f137c603c48103dd1c0e08b846e8df333e454c46f3873a0eb236dc2e706ee0ed2354c4391ed51a2e11d8689823e0f8a343ce211c5a1384715468588763562341c6f90be519f62508f1288a711a420384528cc30d543da465188862a62305c0e108d117be0f28d148007061c001407989a601e22c8c4d91c39159e2549034800f025400344f580a2359223ec095186d0fde163860a8713025427a438788723eca1c2c49d1f850a5e17d8388833f0244603416d804a180a087c38b1e4d03a61ca8c3a81bf02342f7408780ca01a4645806701be31fa042c3f708f9020601f80e88003194403480630d0a043c1c28de9070e1a2c031806700d2376c33e80810002021c042843102da05a43858dd11bba31c408b819f0bee158c2b3859d0a0a169414b805d05ca35a41d482771bcd0e1e087838500c601a42168429070e048c6e84387885210b433043858b2219f20bac3c1084d043e32883850d0a05d4345867d051601f401f810f09ba019403484290d0e31c434185f70b8e0e1c62f82f106521a020bac67d09ba136426a80810002021c042806900c6019c218842d0c3e05d40b7870b1d8639dc75f8c71022e17dc0cf859d0ac6159c14b85050b4a01741728d97075209dc76043858ca219f414583850d5201f2330c661022e1a1a1c2c6850cfa01a40318431085a1c2c63885f70b3a0a6414b821d05aa1b6c3448703070a0e6c37946a980320a1a344c4dd18f90e16342806500d21a2434584290d0e31c42fb85c7070a1a0a344c06500d210c4216870b18e217dc2e383850de51a1638a842d0d11196616d83aa8ca3196432886b68cb3194432c87010ca219f463b85990b7e19760328069194a1bc232cc65101e2197227dd06509f63c12328c67d09ba019403480630ca210c482c85f30bee18542ce85c718ee0a6414b821705aa196410e86850d521b44834832305e20e1c3755069869a41a47ac87048d5313741da80f1069a0ddc7ac865e8d0b13743578c7d0d51194603480670ca219ec21285f70b3a31dc07886848df3185426346598cb21acc07886f8a0d30ddc37c821d06ea1b4233ed069086210bc33e5069a0d21b042198686a0d341a421986c518e20eec2f985d920c619aa834c68918e20eec2f985d920c61982833c1b703ad41960578e36a0c7045c1ed506189ba0c8c24384d098cb3194780505f86d20c8a82ec06900ce416e21285f30c2a) (ReplayFast.packedGroup 6 0xb0c0034c2380ee308a28fc3910a3d1a2e219868a995b10bc656460d809e1832004c04f00110ae60a49010856f0ae426e82b68c1f0fa43078fdea19f17741ef4e579c52368c0678e568007023c001508f85ea0c525bdd08f16f62e826cbc285005d27368678d96937b26f44e6514b89a644a28a4c237057d3a162708e848243006c09051478b7e32928a2c20b0041450e14383cd04160f8a8a0c923025a2d5a89fc09b019144f60d28180a2770d6c3be5139851200ba891c48d09bd39ee6d18ec902963aba736ced51dd613847764ddb897a06ec24b4d99804e408a6c4cd991b1239ec73641bb837206ea6ccd1231b3106ee0dd802096f70e745bd4b499bb62d2289bc9f7088627d2328c6511535448e0a681471b214476891911ca26b0e4c7818021016a0c92795c0771e552d2659e83a1169143ae87587d307421f1a899c39d073624ba6ccce9f1cf63662898c047017d44be1c788d6a25b02840518496a21b12848864c23872a308a895c4cf1db513fe27f9020a2530e3c26f511da23a2b32891d12306a2448c1af8792a24344841a8835f0f89449e0b0892a933334944cc4b4396860d441af87cca24b0d643e05123957e0d643c851218f6e0d6459d511f96e21fe41a98b96a23b2b6c1a987a0934b263c1af87508eaf26941a8835f0ead26964d283590ea92d0e5a183590f7d0a8615084dea21f0b9c887511b874242ba88cc15304f6109a88bc3bb08413cfe1d08f3ea22b031472b51139a4243a2888c4391a963d6279fc2fb1e7d3afe2ee8ebea21f0e3c1da510d895612b4514433f85f60cfa885cf8519f144261c98324a20f1f7c1ac8b7ca20b0d541b087c8a08f0d5459f43d187a2411a28fc42b045a147a853c217214d440e1158328a2030d841aa8756a0eb41d41ed50ff830e025c7ba49c5938a12841dd816111953dbe7b78610a1fb0bec87d4cc186d2330287dc1b1095a17aa7bdc43921963dec2115035a06a43a22aec1830ab940b6253902ca1f310d42114f11898a3c4474050f786be0d443e350f5885626fa19fc4b3018a0cfa833c153084d0cfe19f83828c2f185c2ed45c9811617241d2503b836e40ec833505b84fa416a879c4cf1cb143c621c84e31f8a3a02780c34f1e6533d61ab8cf51e0143be1c990a09ca3033c7284d05895610e468283aca1db0e6c1ce8b78a1d70e6c1ce87c4a1d30eec21150e791863a02872c3c1096210dc84dc12d07d90cfe84d833e8427084c1444fd39fa61082871c01f060d438618a81751ebd437e0f18f6c8b6b0bec1cc85b51ff5083e1078250a1bb05d41ef4ce799ce171286dc03f017d3d861798f609ee30bcc7b8468389461a0c7ce50d98c0a0eaa7f9cff30755435e84d8f009e1309ec78450d58872428a869c27b042e0ad27c3cf870b1d434600b801b017d433e2e185ab1ff143361ce8e768c0b175c3024f4185f60e647a050cb887212b42714f6389423d8c85750c98c32179c1f64e4d815e39322adc0f909da156c7fb50c789ce161411244f1813a03742a084f0a18b09f46cb407d80fa03aa861c2f51e15430616d90aa98ef09f463b4d4f9a9e131a85fcf29068108ee1ca842f003201cc11d82bca17b06f40f950bb873617ea239c4ad08e542e61ce8f46a16f0f0421b84229a3b09f468e50b585b60eba859d0b103dd26f63af8357137942c60de81bf00410af614482bca15f10e4810505f86020e4c82f50ad84fa0e1a658c39919623c027d4c04f1f510ace1598f589a4b0f042218d24a15710e422c50a98602417a853c2f1064542961d09020a147352c7b250a186020dac191509f887611627aec39d06aa3d7268ec2fb074234741c0509d8742138a82dc2fb20b516d62e185b51e811a1e1808686a13716d42e15099892a07ba84bc4c90c36175c1cd83aa80f301e4142453b873614ea82cc39b20b1425608b88cc8d0f0dac3435093897a0f4c24b48d5822e2352847c3a107362e1281dd03b03e542361c8807304720afa845c42d1f914206756814b1b4101e603c8f49885641a261dc3a116f926c678884c4885317cc2ef83ec854f0124022832880f301e421489ad00f210a414282a7159110a620c8415085201e414282a7187626c20aec15d03e530ee15380791fce25a425384c70c2617744d58e21118d0a9e2158c3b054d31ee2158f4898b710b463d442980f2316c2148ac115860e6c13d840713962b1a62dc07918b62b3425083bb02c223f27abc11719313cde250868320f5355679b8f5898ff085c632cd551ebd316e03c8ac492ef0d546324429885225da4e5d07b1ef6171a4e1cf570bc5230e08b88c282d7087463f407980f210ac1424079883201e40b54477815e0c4a0b5c47702d609ec4e289cb18ee275a4dfc4d31e2d11de20c847692ef126c7e4838d050911de23b8079a11a05ac1448c5b0032301c03c45c7888612a42714477882a09ec0b589bf13a6271c17a908b077617142e385ed18c6054c68c8977036212b423b49bf84f6128484789bf2102270a816c1b12059270e1dd8161119926fe4df827b06b6128426486131ef241ec20789c2a123087466f508f938231dc4e4508185ea0eec2508d970b8617142f585ed035e348463145ad843a42042d6831082d705ac142508d85d60a12845c9c71b2e2732839d0730bc542261ce84e2a10f172c30850858772128c78950838362)))) (q (q (ReplayFast.packedGroup 6 0x540b3452d97f6010c60043b389360eca0b3c49d22fd029624c81a503da300c0b380a5002a126424e81a521b62eec66e8c61184a2c3468a8c8306f20cb42964c2585da033c6888095009a345c1628c250a02463a612c0670b0606346834c039806025421680a5005212640d281ed184a01b4288850500ba052465d840f2371300e24c81a503da119c6884171866e0932052c171034a02946124591809208fa052cfc302e202940b28591002a06948d48c03052612648de4c03812a126424e91cb180546a604a849b09321274024823f0516300c0f6913123513f0e0b880a502ca164400a849b093a06948e68fc3009208fc14582e91862473e0468c029f8705c47e1846718613f0e0d28015014a47340468fc31805473624c849d239707b46a091a89f8705c40d28fc3184b12640f68c249f870a2c0b880a502ca164424c81a505063f0c14891bd83da342a7e1c49903da343a64cc03f0181010e021849b093a082c8de40a5834a02920b8c1a502e2029624c8fc2802b12640d281ed002a126c82a8c9900520294630801b08f2120424e80bd01c607646838c25027a02340368cbb0a2205240e58fcf02650296240847f014946a65dd80cf18c117be24c85ee977712640f68c44961b1ed41264015802a06948e547b5893612643da8b0d06a22eec08b894e8f6b126c24c849d069e0d543da4c6b98d6350c62491a90499472e03091b69feb3fd417151b99bee377c0bf51b7893207b45f942a385460a022c8c01f0032164229ec53d001246ce0078244a32b1cac057887ea12b0bcc1a88312a05308c48544ccb87160dc46654fd384fa3f4c1c04f1788663c5a7d7d029038d1ad61ba86b49f5710b446b49b193623d7a15dc2bf0576085c13d8faa99b73ee4116830305791a262188cda847b10c411e86889eaf126c7a6c4311f91306e678825719e52d9610e8f5e939302540498cfa826f03dc0a481368f6b2d9408b892c8a2b42544e4429b85363ebc1ef430b893612744638117135509361a6824d06160d7c1b080d50a2a1ed45868c1b236e46e260dcf7d093203c47a681ed184a09d41328d110b423432586c49b093a2d5408b89228f6b306c5864515849a03540688bde86170354068849b093212748d98f57015e1ed44968b65022e02b48e58515061607e45868bfb17ca048c0248125003e04047cc823e961b01847f6803d193d145610b849d0932126c5b2892d022e306c5f98be503f22fdc28a9005232a2fb228acbef030e126c24e849916ca24b408b8be50246136c26c8bd702fa023c080806d024a145400c856516de0af45a981a1215a2c3260dcf7d1fda306c13a8265194e168465051cb893207b46304f578936126424e80f11e9a07b41878bf3125a2d947f68f56a36702bc8d94f4d893203c40f6830a8f6b126424e80af16b90c2e685826f17e5093624c824d0fa20d348db424d869a11e424e847f23960c2c39d87b5022e421412687bc86170c3c1858f4d23970d3424d849d0f921eec1ad87df09b611e423f834104ba0ed27a6c4a122be3d328e4c62122ad471e0e290849f0b3e141ec51b9893a1c8c8dc835f10ed47160c981851a05470e07b91c1830a04d28dfcf910b0946f6152823e98bb0aac62e51bb812a406a8dcc499112546de23c847f068946d65ab83610f7946ce24c849d110946c61ad835f0fc146be0578884a35b0d6c1af87e4a3570d7c3e451a9866e0ccc6a2509b8962426a6a7c3c1086e353a8d3c15320ed44b60cb914c84231274108512ba25a0082778d12b1de1337e66f8c929b0b056c0f94237872208dc191404f809a013c0298d84a0430e6c81051a5894a0e6479c51678726459a8d1c1171181468689c820b005d185e17a83bb043a0f6413e8616a33f10e4211519d894e131a8cdcfcf0ac606728ccc39306512dae21d84a90bf51fce5c987f306a62daa231c1f908c5465e046805ca32b054c0f88a7aa3270e44195460f85a203dc0ff860ea323045c4b8518f8052408a8c6c01b0171462e04f80c8a31344b405c4c579e42315a609c38b1825080e10182c9048d461e0129022a30b162c28b51839072202c09688a2a303041c09e517f807202fa8bec20d04a102160428ddf07c545ee027805103a145e6216817a887f10fc1cf84e2a2ef16a4832517587320eb23a9c0af0ea545ce1c582ed18f945c6251844309c51d568b8875906b61d528b8c36106be26a28b7c4391d7e3a028b6c43b19f23e562ee85fd1f293dfe22c8f7f07b1404680890a2a2d710e46329117051a11628b4c391057d459e7818322a1ff0b1487f51658bce18aa8b1c1f51ee903ee21c84a107823d9427f86130c323de42f384f907d6014c07d4f75812e0b147ba514d877617842f6914d07b53b067608420a2c301248a24005830a00128afc5dd0b520f7c0e28314834701340d1515d821605028adc333227d45661678bf8a2af0b2410182448a4f009c293515581260172379c61b0bae1bca8a9c35509563f92098c13107d93b5e76b83e91da50cf6179833c9edf3dbc819515185aa09e28a7cd9107d2367a8a6d0e90226054c0bd50398772128c0b05011832e07ea7efc1170e2138361dc86270c5218ac2ee85df09f238327cec43120720f8a07dc43b09463e741e08423213e428c16583ed01f6025c2ae4403880604fa36dc38d0db51c462548710800f) (q (ReplayFast.packedGroup 6 0x3fdc07180b9017a028c2bc51d7a1f618a28eac1ff0445474e27c8f7508b13b7e76f8eaf07d23bb21c0c28d070146961aa91a49f87051c5f44e518a5e001a239c12d08e5383e2178fc29c0b07e40c04d739c1e35cc0a48e049c3f394470f51d19afe051c6be4df381aa034c6f94e45829239128e6cf970a02031a8e5c431042146f625184371a9546e61cc865899bb01dc66e4f8ba1263e2c8c551b7896a13428dac4a71a9543261dc90c8a25710dc22c4f3387863cca6cac14d1b2922561c9832a8a7b10dc201d12b08b1032e44a83a11111002e19d80cb0805002629e800b0011373e03180691b9d3ea60328fa884970b4412551b186e20e2c1954fbd9e060ca259ec1ff1f79198659e86609f7b014c1688fbc9b6f12946db51af86a20d6c49842e5858e115c1725019895e406267ac5a919e9353e2518d4ea3530104092519780ba410c0138058a327379c5e0512586a24492629d0db18a62fd28c7c333231544ae146842098db3f1c63690b6968f00e48954a1d968e1cba3bbca1d231e1ddc1a88768a31f0d4c1af8a28943b1d9c50783591439055616381549e473c8c8c55073843a41cc683518780ee10cc15e5185860a02e211bc237092232b28bcc275057d456e16d845ca2b30d6c7a84ec99d123b240a38eaea27b0f0484d4ef3814e3bca88ac01d00320302887c3010185440e8d78730a1ef10ec6884e9d892607620c6c191031a3a726e6c4a91b9942262559088a1c30dc48874e7d871639f2696c38d1a59436e1618bf8a18f0e4488146b587221ad2849c08d230d41160d29178a08700948cb501b81a2456a80ac33122b1335e1b48cd6a01310b489e4ff781c6351a79fc4ab1e7d15860dc909280db023c2b0806c9fb302dc05a83d09fa70e3421782e71f8708bc15a4fb784ea09bc0744cdf843a0d6c66f4a8586c22a127c4c19705aa1172780c3b91e0205d46834f7f885a08427a1cf45137f10cc4df4f3387720f148634f2b87ae106a644cc8918b53c7609d81109d7f12a421d8e0d1ced39f61b983249a97352c2634e7586020d0263ec38b18f939ce2198fc89caf0ee484d4df586b24452129c25301852f4e10e8f3302ea0f625e8cbd117a6110c5ea4bd1887210ec5e84dcd8782110c1f64dcb85da0de26e4c3b91cee45942b34dc788723afc7af4559887615626e2c3910645094e12983b49b870ee46834dc18bfe177c84d4dbf8ae2071a6dec241068d36ee16182e29b7300c4111918500dd26ae05789aa9b6f0d547884db586aa40ca1eacc8307aa3d0c7ec4db3a1963f147af4dad887243a2293c09d0a4d369e022804101d5359e10e90e09a8f00fc03d4d2d88f2120c78e4d1789561bf48444d1185b611621edc5dd0ad63edc1ed4d07843a0f6267ac46d0625337621981809907007400c80b8968f02bc4414b3da0862d1c1af8361167931868d891b4984b0e6467a4b47a0862e14821835d168d300e72a8e27019e3682600cb75073a2e6a5ddd0ed173d198633087e70f860d3c3e847b99cae1ee46fa80d51b051ee606980d11ae9198633090f70f7119861ad8660957f1e8c3d4835b0f652776243849503b110a683d83c108511a3e7328db1019e38e230ec1a503f5160e6d68daf09c2369a2acc3b91efd151611691928a6310c41f1447b842e09ec611446389a60842226c4331e55072e162858282f30a94006413986aa0d6c55f413780562eea099c5010aae3fda08dc14901ee00a45dd811b0a8a1422084c137020f00a4600403d807a0182066c2c30c39031e0a5915480130024122405980b2371c06382c51b95031e02c8dc7018e025408340c7818e371406682651acd033608480cd1b7206446e04109818e3714099810904ae370a084cd47019a36e4028901b0a0204242c1413398c2031e6d980591b8e0b0c0668db90272359c6da8dcb1b82025419d847a80b3016413a8d6680b337046d9805904e2351a02cc0cd1b7201640638db480b303346dc85311f0201640a58dbd0d1e36fa02cc0cd1b72072c02c81330ab2024c6db8dbb1b7a059480a410980ca36d2083c1391acd03360668c031b9903364ee801700c2359c6e580ff1b6e00a40838dbb00ce042406681f31b8236fc0c6817908c6371c04a82c5034505e60bc88c088070b3c61240cd9b66320c0e481391ace300c6e6844d01fe377c6968dcb08060f946e280cd06760b3c29985970495320e09e801701fe01846b38c03089a3732065cf23019511366db814d089a36f2630c2611b89309619d824a980737042708dca832702540d1413984ca371409c8dcd1806064c6d94c039b7e40246de415588ae0552600cf8900b914fe1f2824a821b04340b14193832636e40c2805304de370c0ff8fed00c236dc011827501ee371c1618097208a36d20c9c1390a7e373209ccdb30272300c6de413984de370c1688c0117f216547c08fed00c236dc00b8139027e103c1a48dbe827336e40c983e901ee04e40e58dc0980709bc6e18c0105a209dc6e4827517f2371c7dd8457012e168c17283a91b9530066d9833704ee37225ddc09500b92c36390872706b61cc22f7c35f06c22d520f2c4bf0689059e17d8fd2814b029473981871ce902960c1818d1cf900560d280a5236e06940b3801504ee17ba00ac1a50932059c0f28c61002a311412683331a2d059e24c81a503da11e424081d8802b) (ReplayFast.packedGroup 6 0x266c06d81eb15e6129c7ee91cb15923cd457141eb81b6242425384c50c2616a42b585dd20c6045c52d90cf08e240ac10b8477014e2b24098d0992331036e06d87630262036c4b241318262036c417413181b607ac09889f30862132c30984fb13d602bc67a84c90226102c63644fb9eae27620f5c0db026210544f9413191b20eec08b907481b7036c0f58131094e131430c85e7100243942058864888b0e2c1b8902923fd036e06d81eb10d10f1e3f082db0f5907ae0f5875103d604c424d8431078e0e3c7e48778878f07ac6498131094e131430d85d70f2e0ebc16a82db1ffe1e3a0f5c4c301b604c422283c703d626c429e84fb06da102c22591fa89f7129c26286190bce43942058ac709f62b526fac49b23f114f625384c50c223c1c30c84f90a79111664983c70262129c26286110ae606c48bd86190bce184c2d4844521ca102c5638aeb1c9a2b82222c4c50c223c1c30c84f90889324e06d83c71363129c9098aca8a7b1994222c66724290f1e1e381312406129c26286190bce11148728f5708162962222d2031eae239a1e3c0db14ba04c406d8f57133904c61e3853d078e04c406d84a7098a18642f3844515ea24148728af0878f129c26286130bba3a04838813101b6129c26286190bce0f1c57a890521ca2bc429e84458f32130c0f584bb24122b4a1e3c131094e131430985dd1ebe085c740811307763de41e39119022e129c26286130bba3d7c10b83bb088a40b417ec2f1021d04c609880f284872c1416d8b548263036c25384c50c26177412181311c421e62098c0db0262129c26286130bba0f1c7bc82fd0a7a26c4649453da4222b1217ec0db0486129c26286130bba388417e4131894e131430985dd048614f41e384c30c3213e420d84bb026237d486090e69beb129c26286131ef226c484a8ad304e237d2873ce211569425611680e88a7b3884574413195b204c457a4243894e131430985dd078e186427c8f790c221cdc4858667120a0eec7408f5f1362046464988fb0a7a090a646c0b7016a323206dc41501b53f96074914508993f1e87480f29beb130c0f58df481b7036c43184a701b6131430985dd1b6f41c474040db894e131430985dd078e036c6db9211158a36dc25384c514ae417c7c6c6131ef212ec113823315e242c46924db7894e131430985dd078e3de41dd8e811ebe044c10b911919273d7c10b83bb094e417c0b0844591fa324c47d43c7a1ce265a06dc42d094e036c1e3879905fa118c52b43c7885a131430985a90bba3a047af8217078e045c0e288fd212a23fa1e3cc13091a043a06dc0db0f261e643cb81310e6d0bf62228ad281b7103c06d4243877615cc25381b1205a05848bd83c711fd036e06d890715aa2bc45758131822e36da06dc4a7098a186c2eb83c104863f941d780db073a2b4a06dc4a7098a186c29b8131238e025406d42439206058457441318c2617747408f5f006a3de463886190bce04c41e08611022e420c08a866511fe0bfc17e82431f1d3e267c48cdc98db27d44fc8fc7086e31b430c815309f23e340bd52158872444435490af21ff43fc22c52138f3e3cd45725211894e131430985a90f3202bc7a88adea41f10dc6884f119a4a2bea4d8cf11077626c4223c113042e4462222c4fb1589090e1e0844504860faa098c3c1088e04c27abc3931ead11ae1ad846a85cb025c1724dcf80ca373a863c303218d47c6072831f017910a6221842882ab06240aa4cdb8722336a306c0910c19149e06a85268213052408447f3a3e21fca8edc14b000944668ed9119184529be537835106be1dfa537c77d06b229ba906c71d06b2212a03ac01900ea011c15e520b9eca3b9430c404b80e6012a1e3c2ff078d48261b88df4a20f3d144c25105a20a441a903c3610e85152621c9088878f15cc06281cf03a203dc0c881350a9213ac1e382fd09e547fe3cf8df515b11c2e38a8c710e15397613e8e5ca24b44945a2835f0f9d41f631082029db3134c76c505986d2334a61dd0591875411e83e90469803128c8ff445398020e6c2295205958e0d7c3cd51ef946a0d6c50b45ef8bde47ba901cf4512f112ee25d824f06d239d2900ca7f06b21e0a8ffc4a5094e28928f2d1e502f547f62198c16a3f710e477651f98862452a8fbc1b71a4947d67a28986a35b46b45ad83610f81358e7a2898a8993132430985a90ad6358c0e351e985b6245a8d7d1af23d104e609c8ad106a22b0a8f9d17d056d479683c817ca35747948d58b3ea3e347c45a083590f7947c61af83510f9547be3ef835b0f7547b61139134987730ec5cc518987aa46228f5c49d1e06376a823d04716a947a648f83551245479e0bd91a902f9005600a81a6a12f128484b4c91872612540dd8233192147961ac83510f75478e1cd8ba6a3c30e4c660512d814e4662129c3010716094a887c21721d30d9c887425386ce094a772c43922593b6e1ca91dc9db33dfc7a24de38bb617348744de189ba0602147cedb1bc60a3c1468de09bc73b641498de29db7379477282911db53e267c480e8a3bf06ac0bd510b877212bc885509188e2341a4e1c43311ad11ae10e8cdf08d611b44e183d8992742446494ce386be338a8eec07701d5476e219807702fd44b627c912d08b533be13e8ceea1c7006c8714ce3a122338a302c6051a2108ae1158dc4a3b3))) (q (q (ReplayFast.packedGroup 6 0x182425384c50c32179c5d682f51e4d2eb65d78445175940b625384c50c2616a430c85e71e4e3fe45d7844508162eb2793c4a7098a18642f38b6d088a102c5b44edb9e8a3b6c06d88a713113b6e7a284151315392e10780f101b51a0e13e8920841f10543418841041e1a0c72588829d9304b42144e4b8d0622e40d8889d05ea21ec7934773888a22d2341c773107e20c441b827d08161a0c41e4773841e392c25387729c97129c725889b1cf73cd43964e4b81b6229e261881d8872205e0f490108ee7131c30c85e71102102c76d420f8462102c20a820f102e207441c8361114e14c41db876b0ee21dd43b28e4b0ee5229e40b820f103a20e41b08718903b207411888170816105410788a70a62124424289f303d5229e41388291ce247d240ec817041e202c1b08716902f08c42058415041e126c26188170a6212442458493090a457440e8ec9032e132c30c84f9114e20e473d8841237a20f273dca4722b62822453c4cb0c3213e43098f79114e39ec81688571a4a22d2816ce7122b621c273dc87322b622e2453c8a7114639c4452481d882a102c107880b102e10c440e81970996186427c8813102211748de91e8903b05ec0a988131022353c4074817841e08c420a88170ff6421c26e840b098640b440e8e7aa05b0c8c178902d23ea0f044134e7b828639ea843c40b093608c41f18491091612148ae8415041e130c3fd8ec9103b065c25384c50c3213e4410882908ba0b6c40e4ec99cf607a47644e7b84ee07a46c4420f841e08c420a810f092214c4414420f8716083c1189029021e12540f7920c841f130c0f4838b093608c466583712052043c7b38487092a0c1420580b91802005c01c84c503de050430c84f91cf6065c22e820f22a139ee73d87fe903f1c641af881ea04f37dc8ef501398fe108c50c8b67213624a27ffcde717393dbe6fb8860937b12947b743f587ea409a088c49702223c0a4dac9b51379366e3f187e10fca39c43b64d939cde364c0a38d9a9bc71d2416d87389b4f378c740407d9b4e01f27eecfdd153116de25985b69fbb39c454d4fcd86c244ea7e5c98312f646e44bf4fbd96b20b6c5844fb3886e09f47604f8d920a23ec481846b11f93c2647588ef19be23a2780c35f0f053b6e402887f21ca20ca725c43704fa0b6c76048779c9621dc17d887897272e4c9004ea387760f044a84e71a33a421c8724e4f91ee23bc47a88f3241e23a22d6c2f3069e16b2444c2ff1e7507ae0f583611111392e17a82f3110d387e2d3857303a116de2db8f4097270d841aa877e91130d644444a45972628a42578a44972712c42598b92936b44043ac83591369253e8d7894f12760d3c4964de997020d643f146058c0a42d26eecb5d043a2ca26edc395230d3706137832298df44ac7848c6e9b530ee41f64d9588b20b5439143d987b20ad26c6c42b05d235be11691688bef08742fb8d069a4f449488f4c938ed21d9c3b887650ede3c043b64c7f9bba37a2599c3df19f208745994c6d97a23bba593cb2706b62c2a5ddcb7b1dd52ba64178eea93ef122424a89f3868a09841a549e9825a1caa4f1c2cf058a36a24d8cd6f028e35c24b2cfcd13c521a675780d31c8d218643090131b1a052c74148619d463654738485b90b6052c70f485b9c32033c725482fa1da2e0c1d08bba9003436422e479d9cb6395422b8e4e8f2f3704688479187160ddc18084b72142095c1a3478f877241ca393d087098d1c8e2ee8f791ebe434c88b47219a4e0f446ed420b99ba3e64074844d02020124105916121663eca2add09122bd14f608f8fbc89f73d440538eda888f0eec63284471d0111161e084432135063e638911718c6063c2ad43d9a2fa09e20f3c3bb07b2429c27941bd837a361206dc1e70f3a079c06d835f1592111406d836103ce2bb425d838b21d22be481482171f962bca222c0db06b22b5c0f3c44503ce1d8a222c1e701b60d7c4f580db06c20d640f3844513da27c41c59028888b036c1b0835903ce27b44f889f321d22ffc25d821713d244dc67789ee83cf13ec06d835f088a079c4c74445888a13ee0f38750888b111406d836106b2079c27d838b2052264227dc78f07262182222c0db06c20d640f38995094e131c30985dd132243a410b8f5f132d0bf639083510e4507ae39383550e45079e0f581e70e3d07ae0f380db06be216c0f580db06b2079c17e838b2052217217ec1eb01b60d640f384a710ba13ec43141eb81b60d8443081e783ce1de40f381b1094e07ac3c8879505ea3d9443d86130f3618241dd840b0f3107ae26981e70362129c06d82fd239607ac3cc42fd87261e5c1aa87932052417c63f879883cf036c1af82fd149e036c1b083590986079c25383930a7a1e3c8b984c70c32179c814844511fd14f617e81b1094e14f40f58a568a7b0bf406d836114a90bf606d836106be129c26982fd0a7a2b0c26386190bce3594562849b081615dc90290e5159514f617e84d301b60d841ac84c303ce129c24e83930a7a131c30c85e70f1e15dc222d029081611148728ad48f1f40a4568453d894e14f42538d6515d10bf606d835f11fa036c1b08359094e0e4c48188ff036240a417e453d83620bf227dd10f18c90bf626381eb15a63e3487441eb898e184c1dd8c650c12085c17e40db81b627dc06d879d03d6036c43341eb81b6) (ReplayFast.packedGroup 6 0xc041a683971e8a26047e5898a872f3b644c4438381e21fec7b2861303af177408b83db07be029c0eb4229841e02147b286130bba0e5c08b8e8107b60f7c4d6821d0ea5083e09d80851fce261209dc20f027608a41c187fb119a231446084bb1db2232446988cb06aa0ede16d909687070214114813b041e441c1c184c303d212ec29d81171d150e0e7b286130ad6177428a896f07be40ac4c18217014e04c4410420f810a0e5c042813b220e02147b286130c36175c2ee84a10706083c4d1835b19ca26821c1cf650c2617042ee84a113521a0433f811702c20f6c1ef8471077a0efc01989a7073613c41c1420f99be087428a83de827704ec10743979eca184c46785dd118a231c11ac21d0ab504ee11a80f11eca184c042813b06e21c6426181e9022e38fc74480d107b508d604280f104690de610e83de846b3d9430985dd104640bc82483de845304e404291071eca184c2ee8117210a3a044ea420f81e21fea0ebc217236104ee078882282733d14460410f83d207ea042c40b02760de40428231164d02161bc8085041e130c1cb8379082a02141078235045206ec0eb810f098612fc09c41d7882a0de42188085041e130c1db8531204e124c24281d6879b3c4457f43b7879a0de60429202821f021410784c306f208c408781ed13b90de620a8085041e130c1db845d0a3a29bc328853103da0de2328c229046a06ec25fc4bf0862409c0ebc1ed03ad147609d8df508bb02144bc83b7010a083c261911d097e07b481d43b7810a083c26183b708ba0e5e2988485072d11761db83cd810a130c20a843107ae09ac137826703da3a246d18ee70236409c75743b7876e04ec1c78085041e126c7a681b70996184c7bc899913350ede04289788277083c042813a872f07b474e413b82763d921bcc4bf1d3904ee3098f7910ce21148fb8864810b102c042410d8276077a042c085021a08c4593808501e23d14086823120be2e4c04280f1076d05ee2488c8d23310436042839708620de408681a5032e1d540868397086202140bd8379034a132c30c84f9032e0f3422d851d22b619421e6c4cb0c223c1c5d68aa886f3126c22e912882f73f9c107410d810a0e5c218817b030201c41e684c301e210546fb81531efa083c40f84a106f2198426288610219207e25f881f0a6208a40dd81de903f12fc72543cda166366c1e685308eab128463091ad0876352a1dbc415076d0e5e04280f1082a1d541db410d8c2623d47bc88f3216e23da042c3970462102c107810d086214c40428493090a077a086c4150352083c7f383970462126c40c843102f614c4248848b090a04321cbc40b13b61054077881f13ca065c1cb8a0893cb1284263861909f2184c7bc8431235a31840bd8153216e353a4edc40b082a276c0cb80ef0996186427c8d4f041e303c5a683978862126c1cb8fc893b7083c0778415181e10c40bd8df70986276c1bc84bf13ca392e24981de9a9f22e445288b321ee21ca607c4cb0c263de440c8d191052209c0a990b723e9276e20a84cb0c263de44ed8431030205ec01b81531bee21844098811216e203a5a6d11110ad282642a90d510ad2796135853093b71aa410748d1872602dc07543b7981e0eda354cfe710311a460dc8f1c88bb450c01743b79e8a2d346b1420f841e0edc22e80db082a3b6c0788f5713ca279c4ed89e12062430222ec3b7082a3b6c2188e4b08ba1a442058f65094247bc30c8f0f087613e46a58459032e0ea40bd8a370d2b054c6a74691876e392c20a8edb08ba10c426586130c32184430d8f7909f23c1c2eb88d121aa42bc3548439032e061c642845902f607dc04b82c502a6405c212808b0d2209f434a48d1941242d451b445d9436291c5058a3918ee28ba1dbc3b71c96117420a88d0975b2a9c5498a9d08864082468c8f7094e131c30c84f908aa102c727445d841e234421884d304222eb410783b71c96234425384311b3614c41e6845d032e060403890b288bb131c30c84f908ba43544a582db1231366e11a822921652eb61db8e4b082a24ac4ae891b128631dc4a64b4d930647d44c4920f12f5234620a83b701b6234c45388d08797099c7a543b7841e0edc72583cb169a0e4c7a2902917250f2e725820f076e10541e58b4d8862450c01791ca964f0e4c2988c8d1f390f2e25384c50c3213e47a28d63131225ec8608982876f0edc20a820f1db610c424d9143079600bc894840b094e131c30c84f90c263de463f8d4b08b2065c7de817b1ce2054c5838f1516990ede205820f1db610c424d9143005e44a41db835b06be10546cd43cb882a0edc10780db0362129c0788b2708160f2c5b68b5116d209f476443cb86b62f045cf906f177d0ede76d8e950a620f2c1db8bad094e131430c85e70c263de421884151d36404c63f815320ee352a74dc4a7098a184c0d88edb1d2a14c41db86090796126c2189143041e00bc5d6912905ea3a6c7fc8b1d1ce22c6a7fcc4a7098a3c9e30d85d721693a6e5ce8e7117353a565d6820f1db610c424d9143094e00bc894841504de3a54205844b18fe09ac6a58daf029a3a6a74ac217098a184c7bc85a908620c447fc84711d2a2c7488891a7233d3a5610b84c50c2616a47fc8317038a102c225826704d63a6c74a82db1ffd2eb676d8415094e131430981b1205a085c29883b70796)) (q (ReplayFast.packedGroup 6 0x12a37bc1b70e411b5e8df91d48d5301c446846918872365210cc5e90c4e0862341d1ed22cd1a062bc91850a8919fe2c680da8ceb12747a14651845a0ada2c6c0ed05fd14ee135827101d114c67a289888a3b007c64544939f9a3c045394477834a043a232c123006511761ad8a3685ff0bfc06d442985ce31f21e9c4350e450bfe1e98f650c26177474081130852186417f84331dca117429884d308660694804914d086a316c1568c0708c911762148f650c320bfc21983d31dca215c17f8433034a453421a82e918b50f4e7b2861b0bae18442d982ff107e1174452889b07a622045ff888f1e821cb222ecf650c2610a442a84d305fe10cc1c68fc923fa22043968fe9017a45dc1af8c4d06da223a214cf650c2617741eb902f1d02209a1e9c35b19c90e5e1ce888687070d841d742ff85fe20c4253822902263c4c1dd887285ff128411481131eca3c4c3098471077617742b585c1107e0f7c8158235042e029c44090592362226c44788a5234a0a347d14229845200cc7f3884482cf0e840b3422b843a0c52114c03301b5087e32c8b2c843339dc1988566800b052c002418f87a61a4209dc303045504c601f91d8800b0b0c0024037895210a2019c0851eca184c2ee8037027611dc019818f03ae04c43408f650c3213e430985dd09260b6c86088f5022e0f7c1ed8217014e22541a69097152104c60eb8f650c26177447b8131092619fa0ebcf650c2617744778e211535063e5518a651eca186427c822882633d9430d85d70c26177447b811707be0f6c10b80a7112a2a4c1a68ce4806711dc09d80371eca184c2ee84a1010a075c1848397026214ec08b81611d020f7c1ed83bd077e1ebc36286c3006602a479d41319eca186427c86131ef217742508131077631947408161042e08641c1821f0e92253433a81c106c2417c3048939073a0bfc79c828d031d04c67b2861b0bae186427c845d0262344416d843b0a3a196484b858d09762eaa28ec46b06c212ec3f741319eca184c2ee8131129511767b286130bba2574098c11707be0f6c10b80a702610e5e7b286111e0e0e5c5908b2f165a10e48108b18872f3d943088f070c3213e41cb845d218242bc07d8bb5097630ea22ecf650c36175c5dc87ed0a3a0d841d6439797962edc3f582db06c2425c5d24317965a2e241aa865883af04ec23b8f650c26177418b81d71eca186427c86130bba128411a83970ca23d9430985dd046a0e5c3088f070c3213e425089290f7e117436c86d7022e05848ad843f1a220f7c1ed83bd077e06240cd821f01523e3a328c3bb2182449a18bc4a1010a0c5c3d58b051e6a2c6218bcf650c223c1c30c84f90c263de42d484a10ca20c5c34186d50872435486090af190a11640c386f70fbe0b5c16e8f3520ca1722341cbb918ee2e9a18bcbb7062e1faa328cb5516c643045b0451da3c62ee223bc0f1006d075e29d81171d020f6c3d780af161104ee01b813b03ae365c7bf41d788ee075c01b80f11eca184c2ee84a1092619fc78444939eca184c25082351e12359453b447783ae04ec8228153006e10b407881a51eca184478386130bba12842618ed908ee124c28e83b706c22afa28ecb1d1c422442249cf650c223c1c3098f79094208d424983bb18c605843414493969e1efc1b083b688ef17741cb82350f523cd458b439796b2388449141d7827600dc04281d7072e124c47843978276075c01b842d01e206947b286111e0e0214107c5ef152e0edc54641d7806e04ec804842d01e241140d28f650c223c1c0428ed91efa17bc0eb83b716323d943088f07076e24fc5a586131ef216a4107831702a611dc23890f9072d0c5e5d28e4d16c1083e3ea87eb18ee1eea0ebc4a116aa2e6479a87de806f075c01b8f650c26177410785310ca23d9430c84f9062e3d9430985dd1c421cb4452836105b6425c44d420f83ae00dc7b2861909f20214107886e862f202c860881083af04ec04284c30c3a07a47f388510ffe045c842840f10a500de7b286130bba021401b83170a3a21440eb86818a7619fe08b84bf9d0229a218bc0371eca184c2ee8085062e12fc0eb86518a76045c2adce8110e514ee7b286111e0e186427c84a11236246433586690daa43547b1843921fd075e7b2861909f2184c7bc84a10a62075c8b588108a6312844098d65117112fe7f384be862f00dc7b286130bba0c5c2988803022e3a047f483da8a6300dc18b8f650c26177411a88051c42220211ac5dd04690c5e042886f010a3f447b2861909f2184c7bc85a90e5221f4457835f062e0c4c238838311591476428853b108d12fe45688a7115d00de09d851d0a6200dc2ad84bf11d1156e250877b14c20d7c05784c9022e23a201bc5310276402428e8037085a14ec60984bf050a23d45ec827d101114ee4248ce30e3914c609d851d010a214228ec4c30c3a13c67f381e88927069482290091efe3b647cd8f7d092512fe21681a5208a40246098f9b006e124e4b28b7688d737a41aa83610f9911765e08b3508d62db2201c39d22a50ede8108fdb212d0e5e234840f04e23dba1c1c439080508a654b90c11541083e45088af218222b209dc20f027608a41c18fe712f50e0e3548383072e23344608ed90e66232c4698361076d0e5e35483831eca186c2eb86130bba045c74083db07be029c10b9199112a) (ReplayFast.packedGroup 6 0xc8606f82651b2246ec28585a5064226b4755917d05020fe41458eb3058e181a158c22f04963a9c75782231d5a0c2406f853f1d5209946c882b1237514fe1258ea7045e3abc1118ead0612037c86d853f0b25092e1178eaf04463ab4184822d04de095c6c88ea904960d2612f80df21260ac629f85068523088c06f832d17fe0a4475482b120be09bc1138d911fee375c1a482871d550ac6111822f05223aa45ff832d1d5e3ab418480df1a8e375c1588ea704de3644003853f8b760d8c190c3a91d610ac686d803105261b5a148cbff1d5a0c2406f826504ae3644753905f005646ec1408d470a063aac14785870561097e1988eb0845f088c756830906423a9c117828b04be0a367eb8d9084bf037c01591bb0a06161c8ea848a845f0c8475382231d5a0c2406f82611d5207fc12f8fd71b2200ac11791ba84bf0c84753829304973fdc6eb4201a3760a34100822fa002140a111c267045e3aac1258ea704020c2406f832d215202046eb80310522088c2c2858b1f22142c8ab90931d52097c6c8424b81be43ac758422f850a092c11742b18402088a154cb7b0cfe30ea125c24b197a0ac41548c168693472484942b19d5e037c7538eb11cd2391c1998f232029092e145830901be32f413983211b223a9c015825b1d5247542c5850b2126408c6eb809318323a7a06fc24b1b22037c43440b9817a02e4051832281bf037c1388eac8497037c13a8eac81bf092c06f8f7d1c8e0ac46c88869019e3844171c3710179092e06f8f7d04963aa41588e471d620cec73480651d4a03cc161805301be32f46c88095019e38447fb8f7318320a2c30e8e9f02aa061c7598fbf08a23eec29f42b181be038c70882b10d163642158cf7d01bd092e06f8f7d01be0b5465d8cbd1b22092c1588e111fee3dcc219886920da3dcc01f80e31fee15342be42b19b2203541308eae8497037c65d8cbd0496384406a834884970ac47fb40df81be3a9c1258d9104d621a2125c0df08f506367dd824a82d302447fa806e81bf375c2bf80df0af63644026809100c632ec65e8ea505c62fd428790031c8e21a40c680cf02d238448f884de85c715ec149809117ea145c2d282e308aa06a206fc57f1b22375c06f85890afe36446eb870d01bf0a4c28880de8e1b3a7c6c8804d052600c40318fbb0a0a410c0a6870d1d520984434470d83fe0b0c12390db044a12bc1dc870d0bd205546d4468b819e391a2bfcdd704ee099475785a11d5115ee1628eb08abf0a4c6dc453b9efa375a277cffd17e9098e1318ea885830b04755448f997632f426f448b84c23aa223dc26f1d4d119e170828b00190d2e7948eaa8693095475742bb84ae3a9a117c25d1d5108361388eae83970eec03b82bb05aa11ea0bfc4991e8505e60c3845a82c733747c98f9880ff24ac3a4894d10fa250a02dc9a1009f134c027805b023a058a02dc48f0916120c246822f1669013e245868b047610c4027817f00fe05e4017404f809e007489c404f89161a2c11d89e906923f040fe808700b60a2c017857b041a3e0c1a580f3074e3df45bb8be3009e2f744f18f9f0396331a1a5c48d09060d2c017827b0af603bc0308beb0afe2ddc5f18bdd1f3e13bc2af434987c2135c218817d057e119c13a834904fd08ee4a9839500ee126c78b8f19051208ec8d0801d01d614ec69e4953845e308a45bcd9709bd18b657e80ed116d11362f281b11b7d00464068955128e24cc00885cf1e0e18b2008c955128e24cc008844d0c5b15244a9444d92ae24cc4a386290c2a36d2008c955128e24cc1ce8011122a19641ab87428023251c499862d124a0d3c008895505d2113449f462d927e1d0c1ab872c80230e7403b843312a6336c2a489250c5a0d3c0084b4d895610e484e4b3589360f8c26a8496964f3f4433f91029333266443041dd873a07748444b218946432483f49d3802e463246ac8d513a52c5e7b286131ef2170413e8fa308e2419c0f84abf85f60e84605487d86ba21f2532c113006528260db881e821b1254243810c93d3047c08e802093cb06140a3903693bb0a4c4edc5170b4a14442c48fbb03fe03346dd822507ca115479548c39186265a4ead12306511c8e08b89088def134c37b44698e4639da1e9c34f073a345a175c2eb071a10ac1e984689343126c4d049cd87720fba4d6c2c1051a181a30fc52b1f220cec16791b320790a868718f2080fb187c03e429f853e0a824ccc999135a27340a38d93066e35fa4e6cd8b066e35f24d6ce6f029a052c75042b981aa0ae44d4c0d31bdd269e74c8ecf028e3af24ccc999066e38f47228d80934727a438d49a1885e3c324cccd931cfd236646c80c511fd25ee25c84d0809702dc025496584ee37023a9c4870ea523c62258b7b18d923a675482cf1d61234650e843b2329231e1ba8f5a918b10c4647439787360e5a1e7c431079e04741f1423d892208f478148a79906144a452c2ef04f1221e1cd8f551ea121f66728f531ea121ce16d86ee90df131430c84f918dd1bbe1ce83ab0dde39da41fc5d10cb11136074844d042e09ec4e6472d845a03a461182d50e5911ee6e3847b1d8120c608b88d283b7377c0ed417582ea4192410c1170e65207e2218d211b4d1efe64190c68eab02dc11991988ea712540ed4239827644d411c80b706551cb613d8cb08e473f1480f404b8472))))) (q (q (q (ReplayFast.packedGroup 6 0xa961518fe7036601e42c6879e854701e40d9878a80f3105403c872900f23b643c240798546147c15280790e390a9615182e9045a03a414e42a385460d342658369054a1bcc3c942a5869a0da415182a50996184c2ee8ed914ca0abe7408788854b132c30d85d70c26177411481131d021f348ba87d885470dc40d987e50546103c3f042a386e21f8c1b487c7094a0d3426286131ef206cc3f2907b04f6147c3d4827d0fa506ce1b881b30fc60d341b487c720661844783911b0fa50a767a2874e83670d3425082a3098a184478381b3053a1524866840b0fdd0a761188369069a1e943e68391085e102c43787ca83670d341b482a5053a18fc3e680f9894213143088f07087e184c7bc85dd1d0206cc6d6911105be03e42ae429d869a128426286111e0e3d742208549054a184c2e0867f03920a743ec42a5869a128426286111e0e0da43e485490fd50a8e1a682db06d235540d9839d0f990a7e26586130bba29947404219843a0ee480f8bd30bba086214ec355234a3fec1cc82fb05b20b7c7d489bc85230e34739428d9cae1c3c80f40b984620e2c6658371008a02e2136c26d05960b4c77b426d9dea0b3477d41db890e12540ed42698e721cfc0b3874684c706dc0ef425f9d0a3a2a12cc5c722ca373212ad191117d092e410875a839710e41ca8433039508be1ab839d1a0908964fe8a1b142e21cc50742239ee24192106c4a5234a25dc16a827b1e7906ce21c82b2833f04b400341459c16386c0a48d7881bf128c39383ec81931dbc057883b112a285205dc841087620f2007c00f0a4102ce6d2814b1d9902768a78da48123027420c80b301762d540488ac28177105c04e40b38822027604e8b5516ba026c2c68ac2813b2d74491809b1426129c26386190bce2d64222840b16ad026e7f38a7281330eec33e409196ae1b3c3688b5b087602445ae90851e1e3d948518b210c3206140a391d28123248c08b8b5722da1c440f0914114250206040899f133a265c461812303da1d4433c89950cf60d8423780af099641d474480ad0152184c1df83bd04e2433c74382db1e7502064cf88c30246020404881ed134a3a22048c0810246267c4cb88c303da3a243a8835908de3bcc4c84081933e0dc41a684cb0c26263c1b6899122ee1d42007c43b08722562003c0070576026413080079c8e3aa40078eab000e384406f80910102455a048ce471d520cec75840818b2614bc89f402d866e408c0648500801f00b4138802d1d5a122c723809101be0204753800f1b2246ec280852b207a3ac2007c53b005a0204007827302890206135802d805a020404c82591d4d02667348eb1000e384404e8eaf01be1894292852b2036391a040ceb11d5e3aa401680071c2239a404e80df013211ea016ceb11cd202046eb8eaf04f600b475682a301763aa2016cd91012a00b2040c09b04f60204758409b84ea003a040cd91011a00b67578eab000e38446c8802701be020475683a9058a408c280850b1f221694170828b005a3abc0408ead0752364416280df000e384401390230a1616942334081800e38446c8802701be020481185011f220a74757802d805a3a9a040ccbb197a0a7a016d01505023aa2007c08104de3ab475380df033e36440038e11005a0834757800f061a02441318bf50a2216247dd850d0526018c02981ff21b6033411284e7095e04540d987068123001c708809b1c8d003e5fa85110a520244016855f001e02ca106cbf50a2214a4048830f0c4a003c2af416985860a4c0b44145800e38447348d91011a037c753819f0a4e083475640bb800e384404e80df053a3a9c04cd0151f0e1892003ce4701323aa4003825d1d59001e7eb8d91000e39a404c8ea9045e3a9c06f8cbb197a02ec8dd82c70a023acc29583ff065a462a003ceb11cd205147578007074e037c199918f0a6614bc2de850706c60c24146822301be424c64c8dd68133090472388e9028a3abc1178ea701be0cdc04c8bf8845f05141178ead04d236441118c5d1bae095c7548eaf01be424c280852b1c8e39a419b918a845f095c754822301be08bc2d1850504aa3aac1258dd721260a32125c2a51a8d08be12b8ea9049609b40a28eaf0586011c1118007074e037c7eb8d91012a08bc1708dd70516424c11f85070b760f84114825f06c909b6111911484ab05147578fbb04be455a125c3091d52088c06f826f1b22092c2d185052126375c1168d4684970514757822f0692375a117c22318ba3ab46a38007074e02541174145800e088c17140bb8446001c1d380df017646ec0a286068447088c0718dd6845f0a2c15282c105c1088e7eb80819cd2391c0408d9101be140484940818a3234c2003c00701be02046eb827502da3642040c007007e0abc040848e813308bc2c940079c8e3ab404c8eaf04463a9c1258ea9066e09bc0038d908497088c15d40c99f2214ac122800f0191088e7348eb101323abc7568e4706660b141d480df231e088c2998ea90b020e941be834a84473c8c86d40bb85160a4c6a38dd681333ab411180df04963a9c023826d04aa3644754829101763ac404c8e470676394481e42919b223aa406f80e31bae424c2808e470c3e3ac2125c28d044602f406f80e3033e375a003c0df000e08be297918b1cd1088e1178eaf04463ab4148824b1d4e0c84754825f0561) (q (ReplayFast.packedGroup 6 0x27c21b2c11711bd0d8e4b7858d1476237c2088117146a20e424e8a371d02176c2e681d71db226fc51c8a03086e0b8c51542af822e45b214fc3571fe50a7661e8097011e35aa13dc71d04f603e43c4829d081a1e2a14ec74f05d61e1414f81d703960a7213dc0f90f0e09ec157829f03ae03e41b1839d06de1dfa1b1c2af069a0a7c0eb86fd1ced0abe157878505d7105c07c42af853e075c157839b0f010abe17580f9055e1e2c234836285d70bac3be82af0f1608743bd871d0e9e072c3c442eb81f20bac10b83650ef60e446e2848d13861d3a1b2c29f03ae1e041cd80f9055e1e2c16d8b6b06c710443c342eb853e075c3c0839b01f21de47ad8761055e1e2c6d98788855f106407c429f8ef203c438e427b88321e2a07cc29f0c223c1c13d878b01f21dfc3c48b4d0f0109ee20a874f0ef21e1414f86130bba1e340d2827b0f123a041758a6484f70abc3c640f981f21e1413d84150f150abe0eb807f0f1109ee14f861909f2184c7bc827b0ef618d43c0878904fa10e4210842508b2116c1e482dd05ae157214fcf650f1909ee07c87850f1a1e2403f81d708163f4c3c3827b1e6d03e638e878d1eca184c2ee861109420a7c3bd82350efa0e4c3c482af01f207040eb836703cd0a7e3bc878d0e9e3d943098bff00ee10cc2ee877d04d2045c1ed83dd190e03c40eb429d8ef603e607c878b215a1e0207cc07f0f1a1e041cd827d139610343c3407f99c23de42ee84a1053e3a04089829d01f2111c019877900fe0a7a07cc0f9053a0a7c67085dd1d02044c1b18228853f0a7414f841501f10a7e14f87ab0f0a2c5c3ea429f81f20a7c11d83639eca1844783842d09860e9c38e871f034a3d243928b0d076d0a7e21683a70f0a3d9430887d51e0e1ca43cc8ed9034a17bc1db40f986c63d9430c84f906ca10e486a90c108b2065c16a829d01f21eac105872881f30d8c1b28f650c3213e43088f07087242bc22c83a901f20a747728433053d0d961b184a10fda0eec0b0826881f31e6431c80f886c70d8c1b2836d1fce1e2a1b6cf650c223c1c30c84f908724304810829d06da1c921b2cf650c223c1c30c84f9094218c431987750872435421f84e508b2025c0c38c2e86c73d9430885731e0e186427c85e706c633847bc84a106ca06c421c8c85215e430422d84e522f611640c38f75053a11141b6837188161caa1b6c23b0f4d0d963ed836387363d943088f07215e1d743c58b170f6208ec3974355846e02121a5c0af100909a63a387350e2e1ccc1b184991e861ce4269826906aa1cea134c34b0e863dfc20882690e890d5638b834b0e861cd41aa874106c612647a18739046a17f420c8411063e378c895874486c70d2c3a1807f0e950d5638b80f10e6d0d2e39a84d306961c5c399838f0d110d2e20b874b0e82102c3a2834b082a0c7a1a5cf0f07361cfa134c2690e7a0c7c14583b9086e0d2c3a08de31d8209f439f434ba1d2085c677873e84d30c7c14583b90e8e10dc134434985f60e845b58e770c4e17742e08381203d0c7e409807d91ee01f47f388e480fb250c1a5895506920c7c03e892b12ba0eec3a484ad123625341cd827d0a3606cc29084bb127101f61a4834b00fa029c25681b112aa246c10e895d07760c344a1434b91a601f4053835511ca06c4256834b022640ac2b485bf11ee257421884d30692246c18f894d0422250c862892a869723dc4ae843109a60c7c1a4891b129a02144b084090422256c4a1892b07820e6c17a827d18150d261a488f680ff3f9c33f407d80fe127447b88131e860d2c49c835511ca01fc4098749018a0c7c4a688f70726134c24e839d1bf6071403e8e4286ab3f9c47b434b80fe478440943498cea01fe18f892b0e9202bc03f4239872608e2190c4851d3905a66008a44806300c40b4431f921603c4409430d85ea3cb4847407d80fa03aa171c3c11cc50b8614682c685b316a427d42cd94ca19f2131c2310862126c26984df0cb60f3c1f1823d027e121413181e911e2335c18f834511e1075e16681d7152d0b360ba8417153d05d60ba82d883af05d40eb8a9f08220b320f0c11707be3c940e3417582ea106454f840f082a2a644779039152d05d61708a9f02ea105c54b417585c22a7c52a81e1118e23bc2088f6d01221e0c08b86f902ea29fa170ca55109e0b841c988ef05c6330481480a70e062a5a171ca9d0f0629fc78286111e0e0b8c8528a8a85c710e454d42e1953a02443c18493015e132c4c1884f0c2618642d48cf509f24074264821702263e2401942d985b223ba16fce27099e38ca16cc4c305b2102c54c42d9953e29542c682df152e0b6454e42df88ee260a16cc9e107ca105c7ee8a9e859b106454e89e1153223bc165c12d1fbd0b1e80f85dd0bfa176c783843b0d0a156473b916308b50b0609682bb8286001a159c43b21450ac60468d2f232d0a9608b894485473d144c641b3a1ae3d0203cc37500f21cc403c83750f1a3b641a6837106ea01e43fc82a303661ecc1b487e70fa21fdc32c85cf1e0e15220d9c37506d20dc40d980790fce1f441a687dd0e5a1d7a151c07906ea0dc43f383690fa20e643ee41b380f20dd43984079854601e40d982a51fce1dd2152c1b300f20d341b487cf094a0a943f684c50c2615ac11881b10e5e0e4c0bd82b10226071c3ae80a7079e14f2158ccad0109) (ReplayFast.packedGroup 6 0x29c05791091689095667c85db0bca15cc2aa857103a20544120c0cf2055002609681b109620ee408b90630bb617942b985cb0aaa15c40e681d107da27340a781512056065421e819b019e00220f5c79716f9079e7be8fed0301030e25b80c2825f04b42588d110bfe177c1f8811584820d0a061d0ef04ae39d2008c419022a004412f81e709a2121c6fe8f5b063e04bc15d812d144e38a406180bd01e20ef451c40c381862ba2097c41900220c7c08a825f09a2121c8db8dfd1eb604bc0618143033e289c3ba8353143504be18f82c1144e1dd41ab8a38823341546a0411588320454008825f236e3d6c160831e822b04540088f5b082e28fa08ac011022a3d6c20c825f09a2122418f811713ce207c523411583ce085c12f901f0bca15c481581170022106418f401184be045410b843b0232105c097845504be46dc6fe8f5b0582203446780f1002104be12f843b022a11548db8dfd1eb6105c137825706aa04bc47081eb1cee18ac27c81430896116c003814b013907ae1d08a2c825f097c08a843b042e04667ca901e822b105c12f812f1bfa3d6c1aa811503ce13442438f5b03d50456097825f03ce134424f84831bfa3d6c24c82af0cc645b412a811503821ff40788f1702320d8a1aac8dd055e288a0f5c83b01e2150c51985d3142904be268848706aa097c0f3849f236e37f47ad82c1025e0efc7dc81eb10050efe40385d3100904be7ad91b709a2079c12f84170582121c1aa849f090637f40a1800700a204bc2a183bf1266174c49243bf89320efc7a183c99e2e23021dfc1b102330ee48b68119226637242348b6b1cee07fc16d8627121e19ac30485d311110d5612f84d1090646dc6fe8f5b0932105c16083551262251c40588cd1e2e244c1a4893c86ab121c07880c3101a06c4402880705e6086488588031a5a40ba12fc41704be13448db8355129237f449a8419063e0e747ad88e3091223cc4ac8ea31a423dea12fc35509a2127c8db8dfd1eb6097c5128a3d146a25cc1ce8117148243c430e8a4284bf0d540f391b7077e045c815856d0bc23a045de83bf022e079c1ed8627205615bc2d7856d0bc23a041e48c8121120f74091825e87bb045c74081e707b617f42688483236e18740fd819716ce2f3c8fe915b20950f268db8dfd171d0efe1aa91b71bfa2ed45c3839d1dd62e1c1afcbb506ae1fa21aac4d1090e0d54061838b07950d5620b80f103ce13448db8dfd06be178c2d783bf06aa223441282f31a5a08ac43843bf81e246dc43f435f81e246dc43f80f109a246dc1aa80f1104a34b44388b6511650d568db88aa85d7087486e822a83cf079c17591b7232a03c41aa835f0f7a1f841a783bd873a3baa1afc0af01220e741af41e78832029c268848705d646dc73e8dfd08a62a94884835503ce228c4388899116a1cac16d829f85f60a7a1aac2eb09a2029c24391b71bfa0d545a0910911190d566fe91b705d602bc3e542eb877a0bac0f38dfd0832105c1aa8b3f123e0b2c5a24355882e10641de81e709a2029c24f84871bfa442473e8aa5064e085c448835516fa07ac58843bda36e3d6c0a183bd05d6079c26880a7090e46dc6fe8f5b000e04b44028e7d230644cc77583570e2d0ef617581e709a2029c24391b71eb603c48848091073a050c003812d0e760d7e1ab8eea857746dc7ad82ba86ab10ec146866f0ce20b1a182c939200e2e2a17ed0070fd90bae0f391b71eb602bc1348225825a001c6fb8141217a09ea0f3cf5b03ce0894057871a844b079c1758f5b1065079e17e82eb0832134424191b71bfa3d6c24c80f103ce283c50d80910ece105c1ab8a15044a45b478b825483cf03c420c82fd1bfa3d6c057876903ce1db217ec2eb236e3d6c50b80af0ee10bae05384d1090e46dc7ad9109107a134424380a71eb62a9473e83272212106424f8dfd1072085c42081eb13fe0e742348417140907ae21d82db072e17ea0f3c0af1eb61dd421d83d2823f0d3c1848f5b093210640f3815d03d6357478b811e83d73d1c4b841e79e8e28fa0aec34f1fe23d1c2d4883f1409047e05e8fd11c6904762898327092a0c144f48f2f02b902e617e81e7017244141a68355098626d40f5811d023e1a0a05cc2fd077a02e41a6838b1ece1a2205cc34d06aa08c405c80c3092a0bac1ac835e85d707bc17543bd83ce0ef406d8fe714ad0ef60f380f10e520d6444541e783ce11ac33f83bd06b23f9c3c443bd95ae03c4447435f81e226420f3c3bb05fa0d341af839303cd0d7e0f583bb05fa0d341c581e78942131c78986130c2217740e081e685fb0bf48d5867f1fce29ba17ec35f0986198417e827b1bea1d5a1afc3bd03920d7c1ac86cb0d92247c5a18415224a448421c90d509fe188c0c3819b074630ba1decb43098610548928777094e131c30c85e7077e0d7c1ac83bd123d0efe2618415224a1ddc25384c70c32179c13483bda1ca102c3f940a1814207ba1bfc5b503660dfc2db43818702403c6ce43819be6216a15cc3b705720e0406891d0876f35cc4d8814d0296380a1d2cdff1ada052c70043818572403a1b3c41706ce28ca1bec36506ce02441be841114690df6501821d07be17942b883b906da02bc3b6436d838e11d42fb436589323d0c0eb4363946e280c1b28a2b04fa0d8c51c867f083228ea1b1cfa1043a0d8c048436786c6))) (q (q (ReplayFast.packedGroup 6 0x2a4214880a81533d6c00484110192105c07680a9036220344078803101220441dc80ad84fa2afa054c0ed1eb61ff2009c0ed0026202c00482691eb61ff4062880907323982009c0ed101203b43fd8255071600241348f5b01da1ff4062801318ea320c4e1880310220a1c72e401381da3d6c3fe81b1001209a4404828d015a02a400980ef1015004e06284b30c9e19347a0837f036616e410384fd039e07440c880fd00263e0409a83b9082e2032146c28d04d109567ad800901da0954134834b017a0a363fe80c51bf1095613480ed00120d4c40240c9895e12cc47140c39fd62f82004c009006e032406184991e8623b2064c009006e032420b8932819300dc004890f04d2032448f8f5b11ba24dc12a81b1043a02bc1dd84b1061a24ba12ac4111269032600480371eb623740d880c308320c7c2088417126a24cc25880c9121e24dc1dc843704aa150c10b8cef125d095617885eb125e17cc17140c9801200dc06185791e322322061c009100e00de0048037082e09a40618f5b019240943fe8805101a06c4208880f09620ee43ff87fb09a610cc65c880910160bd47968e4c81932ffc05e40c38822030c0648419063e0b6c40140c9882e106418f880f101a200c40483b91f662042061c0c310161e4440240c38832200c20b8f5b063e10443fe864d0c9e2034407821d058d01466838471045500de004803700a203c413480c31226252c057893d05ea359c20b89468187030c078809080a300dc0788364806f00241348499018601447a180c911d60d7401b405188320c7c0618417082209a412a835d124e249448683b905b6014212ac419082e0c7c7ad80c3082209a412a82db121a236c48a8295122d095620b841104d20954057828d12a2245c83983bb12b10a361348f5b051a236c48a82958772244472682f52106169a146c0af0f1e221c49f42558832105c0618411124a249c1dc831f121a01464948fb3124100de5f083c8801310447ad803700a2105c446888b106a00240e6c419112100e605e80390d01015e0fc805680a312dc028830113e501660698e3b029638f2028c0c9006e0a5440c8037052a3d6c008828d017a07e442982ad20a60e940288059039a38646f78d7101a63e2a0e6c12d105901467ad8011017a07e41569053074a01942f8841902ee41e412a828b08a209ec1c081cd029601446bd81551aed0ab60a183b6852b27dc0f7428d882e106401b8f5b014e0a346699195048628740048fd0851b105c20c80371eb6085c14a919504863f44468828c852b095c343425f83f2218212ad079055a235a121c71b015e20ca0e6cd711352386201bc419082200da051c0d301aa37b202bc2b910c100de01b805701463d6c20b80c3022a073412180f11769090e20b8f5b0186028c08a81cd16be2cac3f480af05b60d744438ba2839b3d6c0618117039a1dc450b8a07015e08740f0c2eb08ea07820e6c0c3039a2c1c078809116ce0b6c0f5c11722dd073608b81cd015e1eb410e83df0bc6167407887e1052a1f5c13e87ee839b06c408b81e1205608742b685e12095045652187f117922da408b80af089a2cca064c2650685028e25b849904be47d202bc03700ae105c2088b871722045c0518b1303962e3a051cb8f22de03c416d8b7e80af00dc20889b8806f10640088f5b006e133420b80570186028c4ba89af13a21d7409680af077220c481581150ad1028e20c8417006e3d6c02b80c30932028c0648417039a0f044e741cd9eb6105c4b8812d036212c40e682f10876167a0e6c011099a0d1208ac4b10b96420c1f782f11b7903261dc811720c600242f289690ae202bc1b689631e86259a051c74d00121d6a02bc9bb12d600244db403783d60f947ad80371efa050c20c84b7082e030c137827504ca3edc0788057014603241dc811720c600242f185dd06fa16bc2fe843b1a2227f43b28e4d140103261378f7d019228543dd8243025a385c75d80d11c91032608a812d0ede281451980c906ba0b6c16f4115822a02bc3d587df05b63ad41878eba822b385c02c8e1518a6384a051d17f01460d1a02bc05716c61fb451f8bb9025a0d7475b8ebb1bb2314c75c4037883200447ad8499099a105c0f580c3022a00dc12f805780ae04be08b87c1143612c40d8812d04a9015e08b83b900ae1dd450580af19f23c941b6405787ca015c82687f50519015e09681b10962045c1dc80af07b640ac7d785510aea17a42b6804d00ae053c0e68e5707de17840c382d11a0e1b1c7d340379eb628fc15d8b2f025a2f2c01b827d174d045600881eb0186105c2668419022a0024258843b057604bc3d580f10fbe1f5416d90ba825f0aec21d8305160a03c40978090860b0aec0d880af01e210ec09684b1060a0f0401b82590b3e0dec5cc879716310c165db8b2d174a0d7416d88868577126412fcf171e3242fc01741159eb6045450a843b1eb6126412f8a051e2e113c5f3425f9eb61dbc05780f114660d7416d8887145904561dc90630bb6172c08a856683d7105c20c8f5b04be07ac51181171d7e03c41be839b143d07ae7ad8419082e097c00481eb07822e220f5cf5b0832097c21d849900122a044df8b1101e207aa12fc4a9144e1b9c37287cf17160c140d8812d0772045c178825f07b63ebc2a885750bd2015c0a781cd07da061c2248fa684bf) (ReplayFast.packedGroup 6 0x47c09086f5027a1b74034812f184a1ba209ec0af06ba3272097c11f02420084346412182420004097813d0c7a18dc231862e827b04bc001806906ea0dbc34e86cb1fce06cc349412f80d2019462f85c50b36170c2d58003069a12640318e4d0c6e18bc7a1863b02d631a432284150c910486001812106de1b7a090c69f0c82048436684d30caa0004108412180060d3405790650b621a7c29c8fe70d2e031406c411f8e0a1bac0eb8003069a3f9c34c811f0dc20dac0488d010c85047e001834d00ca0e8419f8642822b0d2c134410580d2018c0338cb518d103f66258c4308ae314203ad00d19b900de2198074804312ec010803900b211dc01c80370462106a06bd00b0301008601b80390466089c1b4830101ae03f488480b50042297a07ec03910d6035e02c80da81930bfc431403986d2016401c90de806f417c7e38369065a00dc06490a900b207a42fc40c9a0b2032482f8bf100b243a41b48bff065a351c0b281f301ae00dc0d281e919060a0c177828f108d035e82f8fc68193417c87480f30192417c5ff8229097641641b4832d006e06946a3841b079e098c46240c9a15213745ff90591fee0602010c02121623612061c287005d02a607881ec80eb0e4403a405986020da40f2405786d60164180805680b30dac4fb90a121de334c26b8385082e0fd41ea405784ae3eb2027c1bd1e89004e6228c4709bd00464ee8bf480071044001400981fe46a2001c01103f20024009800301de013c7ad803900ae0324030801702823fb44d38417073a016202bc0391eb60024196804f1efa03bc001801304de106413a8265082e016464981b100ae02a41a787bb01861ef2054c4b31cbe37ac7788ef900c6413419c833b075620042e885d50332023c30484f908b20f9c59e405780ae030c3f682db0f55015e1e38114809f105c7ad80090026000c07780390152013c02b800901de00e47ad80130006106402c80a9009e0ee409790630bb63c1c86640c3822e12bc1968c9300ae37440d8812d0f461f042ed85e30b96175c38389cd065e42d2027c0a91eb60024009800301de00e420c8059009e1fb43d587bb05b60d3c377404f9eb60024009800301de00e420c8059009e032406b8a15160a030c5b140d79eb60024009800301de00e402c839d023d02a67ad80090026000c07780390832016408a80a916be1fa41ce815c81533d6c0048013000603bc01c841900b20454027811701521ef43d683c7069e08746d5816d053502a67ad80090026000c07780390832016408a804f019202a450b8b070187031416d8e5e8153045c17980af1f620bac0d88a0680b302441798059176a2c8c3f08117015e0baa02cc4af00ae1f7c5199065036203140968e1e80af12bc179832d022e37442f185af20ca324c0d88706809f1064077800305dd00e607680391fda00e400880ef0026002424c804f009213341f085f50246049407f8103020a104420c80a9092e0c6c46b81731e6209ec22581d706ae216c2c1404f80120cb400180ef114e104420c8251114900e607780030026002401c804f00b20cb4875830906560c9c26e849107c6030c7218e9900ae0cdc1328e908187045c39440579c16363c7218e991d1e009c19b8e910502097474982011d2d013e01c801100263d6c02c832b064e137424883e3009e03f402b404f81de00240088f7d04ea09940278e05205d013e0278e971d223a646ea85a11d1d01667eb801113a6320c004832d1eb6004c0fc813d082209444cc4039802207e401c404f865a0e740654039807210447ad8142807309bc009800904ae2662001c6db0006030c20b81228007002419684110186013c26b84990072004426682a1082e34a40928041024210640018fed0226016406b412184ba47ca06bc009065a09e416a80d721d630ec2298cf90bc616bc2eb906501220d5c1d740d79c5e28745b59194818701640018039002600247ad8121082e09940618009065a004c06b8e2f022e30ea090c059000600e420b801300120cb47ad80c301ae045c61d814501fb10440a140d780120cb47058e0921d603261a983570121030e1968fd104863fa408b84b303620eec74085db10ee13ca027c43300b2000c01c80130012270c02780c3019217c44d981171fa103262198f7d04de45e2061c51d01523df413782bc81532f8c5f083330ced0166001839523ba12647a1827b002600e420b8f5b0012000c24c8f4300b202a409180af01220d5c72080c512d102a608b89ab0495016609180591c1237b41998e0a800700e400880bd093202a406180091e86000c4c1835704f5030e0fc8cdc800700e405e83951fae105c24c8f430026030c00189c300b1000e0548003017902a605e8d41024208ec82a40398722004c0048f5b0932105c20885450af2029c178848d1386048c01c8f431fae01640018963096606c4815856d0ad217842b984f301520d7c7408bbd06ae1fba054c1b1096604b480c83c103a203143f54059822e2612001c0111eb6004c0fc80e31d1a21847418dd31cce46040018e788073105c1c88579091a270c7ad8545014e104401c89d3028201640048f5b13a6050405483570e3102a6008812304be004a02cc417024600247ad851506ce40ac2b785370eb2031406c80130012004406280d703f20162009c00904d203b412a801306ae)) (q (ReplayFast.packedGroup 6 0x5348aa400b84e2002c00a825d00be325c5f28ca1193632a4049804d04ce061c64f8cab01130b3c0d9901480bf031c00a805f17de2fdc046814701122fa2046c05f04ce2fec063825d17fa00545f781a307ca002c16a831f011a2fa406b91c30a9e165c80a823f09d102365fb808987f630442708c0c80bf097406383e5002a00a402f8cf31a460534049818700ba14047cb91c3198a0fec6a4813d1a89017e1338029018e09740d1801500be347c6788187029a024c0b88d3880bf0f9400a81ff049233b402f8149196e0fec6818089011a04c4621824d066233fa044c1950401017e01483e5002a017c2808f911f2e091c04482d1196e0fec681405f802a017402f808d01aa04c4621424983fe00a41f282d5029a024c18f805d0a023e4480a824704920b4411fc3350bf5068e1f28015181233f46a18267005205340498d3700ba07fc2808f911f2e091c1688d5f07f6333c044c0f7011105c616781a2827b0b4c0d140d797f62ff45f2860f17d1023600a8093011a3082063c49b0932106a01ac2b917f600d45f2400b818e097400580d68027479c091400b8026126c24c849d04e2415420d83e5047e07a46a081c918d605c409e800b189d05c6067800b02e2356a11fc49b093a046461c84990936106c1388499093a11fc77e8c7318ce0c3c06a80b90f85035e5fe827118122f7c24d849d066e093408c8bda8027004c68580c78092005424d849d09b2048c28e8c33047e0aac06b4013802a126c24c849d0a3a33ac5f9802b0836097413883e51a1a345400980070296031c8ed850105923e4468784e9065a253c173828280270054675809309b613642a582951a36004c16880d518510aee496821d12390ae60158029193d0a5602283b283b3126c24c849d129e1ed408b90471719005600a8479090207e407681d905290ab65568439155506ce2cb81b2852b136c24d8499093a136405e8294802b00540d5429988860a62150cbc708722f2214dc43b11710a6621d8bca852f235461f4295964e004a147c5f305ea43ea146c3e50581058e86a84391e2a065c0b1428788720a062f99112811f023c0ce40cb872e032a131c6131ef22194692886680f7005c03d80d684b32b5412ac93504aa12645c7825916fe098c5c381171d021774541888d0bfa3d0c58990c117223b645a08b7508a6185a131c41704a90966097825584b209545c34259937209645bf849b08622a0c8a5888c84b318b412a8b8713723d9430c888d09f208ec5898415172243045c742558c5a3d9430985dd126a045c7408b8e828b0514563840b158a07cc5668f650c26177412a8ac883e7098c0a2c145158a07cc20b8acc8323025c162819083e70a0412c8acb149e06dc0f986951591051612c8acb07ae0f941468287028a23f2146c259159612a421d8d591c1a23f2143c259159610ec143828d08b10a1e12c8acb08760a1c22d828d8bfa17746e888fc850f0b1414081c90d4e061c04b81cf985a064206fc43b077207247b280df05664214311861913ca179c27c8fcf0ace427c1618097039d0a0606d8acd082e2b1412f867f1599097e12f826388222b1a12fcac513d6096456582cb11f9096612c84151589096612c8ac908322b34563867f20fe184c7bc91f7149d095612a8e8084b32b242038ac50776103412a867d1599095608b88fc84a712540d78f770651092e2179148840f06f46f8400180024852100c001167907ee0008f3283d700042e441938002064a0aac00102a907960008f8e834700040d141e180023dd2094c0010251073e00084f4837b000427541b38002148a045c001011506a60008fbe832300047f1417f800213b20b9c1a903f505b610e811703c105ae096825882cb0e6c1d08a2082c7054c8f2415d9452067c49d4145958a3afc56340999242106420b8b5114e22d2c08b814516a602645a74145969612640ae809110f23d0c0a2415d86ee000c5604145969e24841d3845503d6024458182db16a104f66268bdb01a630e2090c8bd087222ea08fc73101da1e82050c40b0c59021e00082e080d3069487a816280cf028440c4065873e112427f4063822e0c7a000c00100c6131c250800080c7047c3098f7900c604f438586130b820004032806900ce04847f3858d010e1bb2033c6130b823de40008067028a1632033c06500ce1bb435187091e921b0478584711c6105167bc8c711fce1a92090c5c100ca01a4090869c827b184c7bc841500d2019c38a84270782191a090cc5f0d3d018e09086130b8204f40318700827b170432e4121a0ba000208fc11f0d7201a403381210c263de421286b682433d94000411f824204f408f86b2827b044c3298001010a08ec33d41218d6e048420a86b282433a046748c70823f045c333406380ca01a43788c5f052e1b6412986e28003000408f86528003047c35d811f0002018a082c0af0121018e33d869b02fe0a140318dce810f317c3694063810e01dc0328069020a3dfc20980630d821afc35e8ca50b8a17b463886c480c71acc032806900c60484375809118be087467341218d5a01940348063194a17142cd85ed053231c410e86d8820b1ae403b86af00d20484032806900c631a40828599228e1bc2090c6c5070e1af2000c0870001047e08f8121025f0ddc0014001800244ba090c65f01e2047e08f81210c96) (ReplayFast.packedGroup 6 0x26004800508f2126424e847f04ca09dc68a83470cc10026004800509b609dc1da400984ea0016004827100120014176800b002a11e424c849d08fe004c1a080290056103c133894f03b200c40088ced09c2340a008c04d0126052c0088cc5198632fc0c38088802300546fb8011014a327c0448ca08063005467f8cab029633446fb80108057001422f800880530024002845f1ab634ac2708d5e80270974004400b8012001423c847f002630241a2800a802700240028499093a372c004825b207d002e24c849d05da1982004c005002a136430540058012002c00a80c707ca00a4015800517de336465b89c91f6a3e5c28080150936127460f805d192e008c0139055017e310a002c02b0052031c1f280090016005424d84d90026048c8f380f5006227240028ccd030a466c8e04005802a272426c849b0246479c07a801720aa0c7c1f2849d006a017401380bf188203f400283f9189100d628085091f2e15948e0819d030632ca018c02909b2005424d80130246479c07a817d00560c7c06383e50012002c6028be908ae4704608854f07f2165c031402b8052031c004800b002a126c26c8031024605f40158035180a2fa45f98bed030a025c1f2849903d207247ea854f1f9e165c2b181a108ae30441fc8062806b136400a849b0246479c07a801702fa147482a849d1392052c6668cb3006a046462080cf18b100d60c183e50936126424e8035198646ec280850b0aae3e442d28159019a33141fc824f04c23354667845707ee0b9405c8b71179a16b45cb40358936127412b80430b2233146648077035a03042cb8045188100ae01484d9002a126c00480310246479c07a801702fa147482a80c707ca002c24e8cfb17de336465b8ceb139200ac6788c1b04d6010c2c88cfd19ee01dc01a81ad0182165c62180458a163662015c3e5002a1264015804519e603342ca8f8103d207247ea4045831600541308cfd006a04cc8114035802a126c24e80d50232310a014c00b002a12640148101200a30cc0118049008a00d467d8bef184233c462189c917ea0a4c4ed91cf19e603541308cfc806b00d40148101186601140248023200a031c004800b002a126414e805f0296333460e8cc318822fd4149851713b6473c2d28cc501aa0fdc1fc82611abd017e00a800b0052401414e81011866012401180c7093230145eb8bfb17ea0a4c28b89db0b4a2ff41fb83f9182100d60149005001604046198049008a008c0638009002a126418f8035053a017c6028bd717f6115c5fa82931822276c1fc8bfc80bf017c1588c3080bf0f9422b805f198634ec00283f91a65017e1f281370a02140c7c8850f019a2fd461a83f9185500d600a8cfb17de308467884ef026d00a600a8013192e002465b80f717de00a400589c919f61264018831f018e0f9424e8c1f0212046c2808f911f2e04d47f091c5236a06c41fc892d19e611f4066815709660bcc1028f8480270024018831f018e0f94005801509b200d402f8c0517d2115c8e18c110a9e004c1fc85970302018e5fe8203019a14b202fc0c7001200c418f803507ca002c00a84d91392017c666845719aa004c1fc8181198a307c2808f91035a033466480431985017e063800900620c7c01a802907ca47348e1403587ca00240058be5192a329c002845719420fe46574031806200d45f2814b192900d60a68fc2806300545f78c97029232da009c0c707ca126c24c80130012002c00a831f00622fbc64b8cb71392042460f88d5094e14046a58f971fc100c61f2845700622f9464a8caf000a0fe46504031812e126c24c88d50c4613fc0c382c502522fa40148192802700240058015180a333467d8ca71392052c08391c28013126c24c80090835004600a849b09b203fc00940098022002c24d83fd0012048c0188c0517ca0fec608845710622742018c3fd00120044005803107f6126424d812307ca09ac01a805f08ae32bc6af814d005223541858d4906a211f202fc47908fe0c7c0a68ca9068e126424e8d26806b355c69f8ca703120534014805f0a0214247c885650406023c6a68043186100c624d83fd0012048c00883e500160fec018806f1a7d00c601a8015001627241f280311a9234ec65780cd0c42017a018c18908ae0c7c0a68ca10062327a004c01107ca002c24d849908fe002460283fb1822115c035808d04d62f946048063179a3bf405c406b980a115c0c48bfd012e2fec018c0cd1f4a1652004c0110016126c02680311a7e0fec6a48457063e0534650808d001234cc615829302a900c61fd801107ca002c24d806b00de00c469d802b019a163c2cb850f0a162fd402f8c35001232ba018c0150016272400883e508ae0c7c0a684570936025462a8c67001200c460a40958312126c04a8c9b1a3e00243068c26812b062427082011a7101be00a89c91aae34d40c4820080d7005426c808d0302010c0358ca71a9a00a483e805e80d701ac6578d510052017c31081ac80d7062422b831f029a0e24651401187ca002c00a8cfb17de0ff41fd809519e6340c0088c2119da0654100838901ae33c2008c01519f602540088c970052136c24d849909b201ac0c0808111aa00cc14582bf04d633f403791cf0a220d640c64011802a126c24c808d0766002467880230022308206bc04319ed023602483b280bf)))) (q (q (ReplayFast.packedGroup 6 0x7b413f8f17072210cc61b8844806f08b42a2805f006e1a0202fc13b1bb500fe1c8822d00be00fc191405f805209cc1a6805f0866231c17482e705aa2ffc03180770d52019c5bd882f20a2065c03a406797c647f2031c7bf227247f202fc029045a0f3c11e82710af1012e0eb820d109500fe24691fc805300a411683910afa03a43df8288805300a46c68f73000a0e44014842b045a2752014c063072200a41448e0e8053018c144806300fa08b41c882b50ca2135403480291fce2064039810d1e0500a600284bd045a017c1c890410ac200a424b803f0096019c1e8406980d2106a031d0c71ee600141818019003a01a4031822d072236346b7824b056e13547948215083612f4202872103a605cc040407d845a3df415b828907220c0c4b24069918e480a031c063083210442254063800a08b41c880690652121c2468491092a084c707851f0ca2106c09183fb1fce057c0314069800a08b41c880690896102c25e83f307f23f9c0af8123031e01f4191813b04f212345a3407d97fe10a4034844b0816048c7f3800b045a0c24145834d04ee3dcc15b8461051207f403e8f6516f623547478d8f1baa35846dc407d8c36175c037cce503ad01a67b98d8c80c70444039881880bf12540dd803f2081012e0258fd923d50176057805799ea1322024c00509bd010e18f8773108100d658987ad018a281a014c005054e049a009c28d04b1002e009804306de000c02f8013008610641b7800315ca00d456f802912021aac19684a908763afc7068d5900ae07cc0058ab1043a370c2ac85dd058a0b7416d85fd02f207aa005c00b0026010c1b78003006a2b7c20c8ae500ba264a014c02900160124009804306de000c01a8adf08322b9402ec1cb15c50126009804306de000c20c8ae5006a2b7c0248add15620b6c014802103e608746e38ae28093004c021836f000600a401081f313de00d456f841915ca1aac20886db15c22ac421d821d010d010e0098417002601741bb800308222b84024804312f6106448089ef05962b92021c01300ba0ddc00180491202004c1bb800308222b841dc81e308322b9483185d900850176002801300c6000c1ba834d00ba002c0348a2b143e1dac508839d07a63fc421a85a913be25b42e88f430756322450082db145d01a6009806300060dd41a68049036201a43e28b3b015e3ec449740698026000c1a6806921d62d24062806b815e45dc29a80d880d312b40098003069a01a404887d3018a088a034c01300060d3403490b904f6001485c84ad0362002c7a187a7043a3d841dd87d880d3004c00187b7018a43ca031c05d00262b3c56e89ef073a1e541ab80c51e8e097c1ba8e6080bb0124031806900ba0e7456e40699fce29f2031c01300c62b3c20c8b79082224bc75f825480c7004c02e841915ca240475f805f88222b8202ec0131fce10644638411013201741e981d680bb2a4c21d8a8e8093004c56f8b7300060ddc1ba87d517322d2c85c8a2d1fce2a3201ac4170025004621c80108027004c01a80db009200d45294049836e004c7b286131ef20174692803515c2103c024405d806a2b8a024c03515c600d45728013006a036c7b286111e0e186427c81c90942435485786d52156061c355804583ee151c0c8404395be2b8c5298439036e0a0201ac013001600d42c68f650c26177402180df008a01f408b8e81175d01160028013006a27140058069006a010c1dc82cd0025010e0218013006a3d9430985dd008a00cc0898e81175e103c5d54045800a01140218013006a3d943098f790bba12840058447175e43d454840458026271401a40438086232c0098035001625047b286130bba3a040e58a648087010c00980351eca184c2ee8e211521010e0098035007b3f9c2c64035807a00a400580f1002600d4005823b00862c7407d840b1635010e009803500862e7407d840b1735010e01a80131eca186427c90c105b6427c2058baa806b00140098415001608ec0428113086212845d78a9309a644a45cf91cb16a20d6c01a403d801603c44e08b990026128401e8ba7098e186427c801300162e9486090d521562c640cb82d5041500f60028a8d1732004c250800b21ea3b640198b4b02260d6c5d28035899202bc03f40319eca1844783861909f2128436a90d52156432c0fa81e080570d6c79340299e8a2602009c02b17520a94573800b002603c45d0401380522c7c0158ba900622a545d8801317660b6c8b740139462134c4e3802b175200a458f800b1efe2d4c6a985e50ae2004c81540319fce2a52015c0a1000a271c0058a95082a2ecc0148b1f0862134c8948ba105b62ec485585ff0bbe17f47bc894521ca47dc5184029952a00147a1800a802b001414840118bb20a02005c85f0022002c44f8015112e00a42088898805320dc25681b11012374408b812d20ae176c2f285730ae21c9412081d0802b000c41b880908122264267828c8017226c00882ff112e105444e80fb001500467f3884c8017102c44c400983920322002c0051fda001413b800b002a093419680110012126424e91030cc2126405440158022001400a849b0932136465488d51efa0602009c0af023d002e0028fd709b2005400581810022126c24c829680230024002801509b6126c24c84d903ce3df401e81ed22f21192005cf7d0009) (q (ReplayFast.packedGroup 6 0x252a028c415063e19343fe8031102100f67b286130bba035401e822902263a04033849503de215201ecf650c2601440418393013600f41ed80a7011a05dc075403d80ce01440898083013610b433f8f650c263de4005803d07ae130c07080ad077638c40a986a90836063c78140ad80ce12540f78a5a8137019c246821100a102360338051060202e47b2861b0bae184c2ee800b1d020f7c10b83db014e46c4070808f22ea2bb2033c67f00a2016406a80d70452037c046809b016a02dc250803d0016019c0e0808f077602b206fc09b00a2035406b8229011a3d9430985dd2332085c7af872281af044c04dcf650c2617741ef821700a23a0404683db225a219a046cf650c26177402880d50066044c1ef8217011a466405383da811b3d9430985dd01aa00cc0898e811fce2152033cf650c22070403384a307722b5c27982fb0015019e52d808d15f100f6028809b010600f403380d507ae00cc3548124813700f42c68f650c26177406a80330226040474080e880cf3d9430985dd01aa08a4089855a807b026c01e80db1eca06dc30a828701aa2ae201ec0d7007a3f9c17f403d81ae0354033803d1575019e02880830042035c06a842d00ce039c07a808e81af014406a808301ae008406f840f01ce2abc55b8f650c223c1c07640f588062aca076cab900160e848b840e7802e3dfa06fc0d514d5035e06a822902263d9430985dd097d0146028867e81370354526405181aa035c7b2809b00a2037c30a8a4d036e2ae41438aba80a3026c7b286130b5217740738051038a0de2073c0d501ce00ca074cd1914d1039e06a8f650c2617740898e811fce29a2070c0d50065026e04d80d501ae2c2c5308f650c2a06dc1438b0881373f9c7b2861909f2035c53c80e1149e03c404d90c114ed038606a8f650c26177411481131d02220206bcf650c261774070811301ae035407383791eca184c2ee8e811571039e06b8f650c26177407081131d022b22070c08301aa08a406b84c301c2021c0f68feb04fd038606a80d709420f5c0a28f8d01be05841dd8ab881bf3d9411a861281af035401980d71eca184c08985dd19f23d9430985dd02263a042078b6681af044c06a8f650c26433c10e85dd1d020f6c05787ae81ab020c06a8081010603547b28613072a01dc06b8f6b07b5035e7b286131ef2020c06a85dd0942111c06b40d59eca184c07083db022e00a406a80df01060e342198c370ffd038601480830866035406f838d1eca186427c8613143a1a447f440df810610cc06f8a1d24163fa206fcf650c260f6c08b880b1eca184c1ed8117100a3d9430985a922b2002a06bc11711e903561748083086603540d2860a81ab3d9430985dd1b6e219a067c35b05b1020e29892030b1a3f9c7b286130bba468c740402f88020b241364017805e005c66e8d96802f135401784d30106323c00b906a81073df427b402f9fda09fc01781f9050a134c0418f98819b044c01980c9022e0aea064c8b101da2bda063c42d0096038462d40c186de000a054c39b001502667b286111e0e186427c81c90d4210e425090ab21aa13fc2728187008902560de858e811f2b5c0478095132210b40548aaf14a22174033800b15a209f41cd89cb081a096204acad711fe030456980a9155e2b6404c80950bfa430456840c1882e023a054ca511322020442e4095811e104404a40a588ae381a047cadb014a023c56940a581b6294420582591eca184c7bc91f715ad023e2618ad715b63d9430985dd011e3a02050c35d015e221a04cc1170bba3a0456b409595a6045c12c8095210a2b6a04ac25915a602540a283730132029c82782f1200e27b47f38a5081332b4c08b825919f21794528857120563f9c4f640958f2602bc0b686db155d023e08b88fe800b00148c4408d800a1bda044c005116d021e0028576810300144df407d800a315a03ac0051e2d01a600280e680cf00148a54063800a422a02fc0050215012e00283b0807f001424b4037815e2122014c429006e0dd4001802903c600dc1ba8003005200fc33a822d17fe1ad405b841907224184208806107b2097402f875108a2294452a8a5902860d5c76f403f806e0dd40018fb9091a305c219881a806f2ffc0058069006e10a4031804b007d018e01b806910b100fe01b80690052019c42c4037a1c200141168391006e0cac194848d007e10bc13880e71add00fe0348391006e00a40758077007d00de01b800517fe018c014822d00d20e44205842f02f632b40b484c103d203fc7f6810304fe125c18c83d905aa097403a8b7b0c5a2eec72c8ee1066e057203ac4c70c36175c13d838303ad00de5ff80290552018c03481e900ea10cc0918e8b006e235203ac22d003e0e4407182bc80c7038c031823904e235ba031c069086610bc0314073800a3d0a034c0051e8600a4834842f086601a433f882280d341a4219882a80cf19fc4284063805200fe15180378cfe2612014c0630052105c0f6803e805300dc01482e900c602047dc849503de25e2031c03700520b9c16a8bff118e018c03385451e8a3f5c005812300d2047c46a8b7b1b1e3a640698e4280d3075c13d8361212d019e138802880c700a40318271046d018e002842f006e0e447b4913909bd00fe2058029045a0e44138832303b608da01bc005005200fc01b827306ea) (ReplayFast.packedGroup 6 0x257a022c033010200f2021c0011fce292201ec001117500ce00089d680630a64150402ba30242f40a0400987360242000c02b001600247b2861b0bae00040188059017201ba015cfe70013000401980310012130c1188029010a044c028802b082a00842608f650c2618642b584f9007a010c02d81748087032c0058f650c2216cc309856b017200a40428113046213fc05d902b014e047403c8f3f111e10e4448403d802e0e4c12983cf02f608f401f402b9db60022000c051005600044c38001008600ac004823b10a50006021802b007a00240008045082a08ec42b80fb10a901167b286190bce01144c44043805600f40188009000210540214045888a258a021cf650c36175c30c84f902ea013c1ad804500ae010a022c04513cd015e07d805d14d101167b2861b0bae18642f38043088a2aa485a8a6880872a9c85a8a6680573d140048043047602140898031082a3d94309856b00c600f40008045005640ac22e8056805700c401e806300123d1420a8f65008608ec04281130002011401586110ae618642a986130942070c05880ab00fe18241e183c500ce291c5e08713025a3d3c032814f02a207d404981e480cf00c401e806300123d1420a8f65008608ec04281130002011401584a10386184c03f8609078a0f0c05580b10c3213e40338b25146e1bfc239909f056605fc0fa809705ae06a2033cf650c2616a41ad831100ba1b0c0fd405d8c3213e487b402b979e2cc40158bbc808b3d9430c85e70c261284022806706b6017426481c300fe21ec3f8407f85ea002a033cbbf232644f451c40459eca186427c86130b8215ac0228de708b611640cd819901f61bec5918a3505ae40ac055808b0016150406e90c2808b3d943088f07015242ba021c031001210547b286111e0e18642f3803d008a010c07d90af0152228a022c009082a3d9430c85e7089622cc14d804480c73d140188f650c3213e42f38091007a0024000841518fe019c031823b00fe34445b6913d16d101fe583913d1611018e000803d00ce31fc7b286190bce018a033ca17143203ec50d4063910244f443f4045807a000426180bd03d238b48ca8fe9088a090a01ecfe7001200f4022885710aa03ec205885280b7211c42b90c110a901160048001006200f402d8fe700c63d94309897d00ce186427c85e7038a102c02240679eca184c02e827a80c73f9c11d80850226018c2058f650c26075c30c84f900ba013a031c4c301f1016e0188fe7092501462058008809f29e463f84591a223ef407d8a66808b16a44be831308e211b46b191f5056610ec22c80a5099100ce019803d882a0022019c0310012480c019803d0816219c07d8864807b08ec7b2861909f200f40ba8a4d2182296a01ecfe701b500ce00480db1eca184c7bc8a5d081606dc1e640318066002420a8031007a20a42618827103210e42789010807b00c42508009082a10c402d800b007a134c60980451cf60024218803d082a00c402d800b09a6304c02284a11e6a1cbc0048415006210c402d800b007a134c609804509423cd407d8370808b22047b286131ef2220c0b1886c807b002420a80310862016c7b2861300163de442b885521aa10e40cb91e502a63c5442340338062211406d800900623d940db840b04c500c60048033010a3fb40048031098603c40f6838f04fe1a22018c03d006100ce0198009047600f600080f11eca1844783803d215e266a01ec03d01b6072400583a31336435433c819b0332073a01ecf650c223c1c25086d5133500ce0048415047610bc1c78c37131500c6004841501e22672004c0510062002401e88ac801300c401e8033115e3d943088f070c3213e425080310002130c85790d5215610e436a819b03320b1402281f70392205c0044045807a405c32b808a806700cc0188044806700cc018803d10c6134c0634033806200f401988a0808b00f4428403380fe02a4542403180663f9c01e8aa1006200cc01e8099154500ce02280f1007a441c01e8f650c36175c309803100662f2c5db800b0736013c5b0802900420c5a027c03d06b6033c10f40338016011401e8031098600cc40e8bb8806700f47b286111e0e184c0228031204210e4551804f00c600cc59781ef024a31dc24a875516c5018e01e80cf00522d8a022c4a10062036c7b286111e0e186427c81c9007a000457986b115ea435485586d5215e06640224031807a018c52b80f10061018e018838f00c631ec01e8465132d00c6028803101b6069406d84c3021d00c67f3805100623d943088f07085a00f407381a5041d014601e9106806300f452b400180a200c403384151eca0c7c30c861109f23c1c04680831a22026c85583a9000219a4014866c813724a401489188107014420a8082811b014420a84ff0107102c007406780620d6c7ac861b0bae33940054051801601447ac861b0bae33940184051806200f4903403180a21ffc033841509a600c468c8153063e019c0288f650c263de4405881113421094005827d1005019e028803d1019014601e8051120a03c4033405180ce03c420a831f1eca1844783861909f2199448484a100a1019e339803d128e3d943088f070c3213e4250894b082a0c7c028d0af0daa4354855818703c100c606d803d0062251c078880c8063036c20a831f00a203c433988df0062))) (q (q (ReplayFast.packedGroup 6 0xd40098fe7002d004e00a801300b200d48ca8115051a090a01ac001006a018c00380370026016405e801500061064138827704c209ac7138d751c4a022416181ff026e14047c8824707d211447164035806e004c01a4037800200dc001834d00ae0bcc01e83130b6214e406c801300b202f402e8e25006e0cec7154063802a050a02ec00104c2000a01ec015002600f413d4057800204bc02c8091006e004c05e839d1c5500de00080c10026073400080c10026005412c8037082e0abc445403d9fce050c4d18006806f000400980c1100d00d67f387fe802f016401b801380021044060801700b203c4001834d006a024402e8065000203c400b8fe700260304208803500ba00f4031805900ae0242031c165001500f60008017018200d402e80f100b2024400984111fce018c510876d146a041421d803c80c700040788059012210440608003069a018c032c2590f8e04143c7841716f9018e00080f100b20244208805780ae1f8410c84170fbd0176078805901223f9c0398a030f52015c5874035800210440608013002e3f9c039805d00060d3405483ad0b9e3c1c73b8ee91cb20b6c01a40138002005c7f3805901e2013c00980910f82286c0608b45073a031472c40138002104400b8fe700e6013c20b831f00260bcc03180af00ae282c0b68a3e80c71dd417e87f080270004027831f082203040098a26802f0004078804f00b209ec0eb801714f202bc2e98062802f000407881d700060d3402c801700ca2984302843b082229d2032c001002e03c40eb827b015e030420b85d314c62a040b688ec802f000407881d704f6005c298822f018225fa031c0c1150d017600082710005016e000834d04d609c47784017802e01d202cc0e10001015e00080c500060d3403540519cb63bbc1998eec809f10640004039874200e2025c4e11d9501266c18d9f013a010e19b825880730e6c3e3403380020e4c1c5800301e5005620880008013105c000c04b001600e407880b9001200e4032803300d2010c1c584d3002a3f9c34480010776012404580510b86019a024c00900422d3468e80490c51010e0048021007203c4027403980720024014804301b6008403881d70142037c03c80cc80a3002401080a521fa0162021c0630072010c038403d8956342471b4009801202e401e8051008601da028c0ef009500f605d800980ae0144004803d00b5015e028800900ae0144004807700b601ec000816d00ba072c019407b8012012c07881d700ee08ec03c840b01aa10ec25480a90bf5014602880ca80f3075c16d805c80ef012c01c807180f6014403c406f85e612ac2794067a0b600ca025c04b015901161d0825880873f9c004807f00ce01a406e8033008a01bc02790890c4e3de403b80011b5a002c8568071010200a40214077a11218a42ef808321ca03b2037c009008a01fc033806901ba00cc010804300de002c038c38707360bd420f91d7219501be0048045095a01c42f6806e80e336b485b80ed000101be31580a909c5019e00480ac807301a40324021804200e4032c0cb00c7014405d404b8096033a028c0091e89012e00480648093026487e8096807b02bc06d4009807a03c426980870012000400581f11fce07bc0a9815b092a06bc0df80330776012c02885f30b56018c03380210091019e88685eb05f6023a024c38f017e01240754063871e03c4038875501d6029c06382f500c5012e1c7843300ee012c0758f1f1fca4234898406384560232028c4231c62039a024c16f009100f6005807300120004019803d00d201bc028827d011901460f881531fce0eec6318067051e051201ec03300e60144031803d1fce016201ec39b001200041dd84ad1d8600f2028c07300120004019843900a2021413e8d1d222e026c2f980210bb216ac05b80911aa6071484740518066002400083bb073642b40f881531ef63f9c04c403d811609f460580d705ea0294010803c8013102c0058415001200cc11d80d5016a02341e08167019203a2004c00b1eae03b47f3841507ca02d4078803304760024042805101320e6c0b5400984fa032400489ca81db102c06a40e9828a00840474037806e09ea073c439011503861ba800281af12ac55f407b80f6035a066c35703b903261e084a905c60bd470e4089817a0454711407b819e032c034c033034a10b403482e90c1501a630e840f03d20694216806923ca01ec7f7406981aa10540d2842d01ce005c03480891e36054c22180011b4e033481a406f81ce3b640674033806601ba000c0010191037e00082ac81bb000409040db8002047a06bc00115590356000862c819f000452f40cb80022632063c001159902ee000882a8173000442c40b78002377205ac00117a102b6000886a814b00045cb40a180022a2204dc001170902660008a0c812f000458a408d80022af2045c001167102160008b288107000440a4081800221d203fc001115101e600088bc80df00045804067800227ea032c001133d018e0008bc480bb0004536405b800229ea02cc0011495015e00088f880a3000448e404f8002224a022c0011085010e0008884807b00045b8403380022aac0008045166e002c019803d01e22f0c6b48043023e013c5ea82db01422dbc010829f1729013e000811f008a2cdc01e8ed9082a2dbc06480af02da) (ReplayFast.packedGroup 5 0x21c190813f0036007c0dc9139060e00fa003c015002e000401180870032007401a8025000e3d1c134822500e1001e000834d00d2019c257906500aa169c0158f070b66001c19e83e92111006600b8019003b02140318059033e00ac0eb40198002008c1ce8034802f023c000c05b0002013c004801d0086006400b404380020244050401d800204e200cc3a10015005e6b18001220e000475f91f48003000400b804f00b6112a00bc01700b602a40488043014a094400e80190012147405f87b904d201946c44043802e013c054800700b6024402180651cda012402880b30296012a032c04f013d0146048800f00a200d200bc04f013e005a021c0911ca63b5c76980431da9005e00b82751fda3df46f083b4802f016c0548007009e02b4032826504ea005c027805b0896024404480a70f3902b613782751fda3df46f08433057d02a6000805b0285019618f8065025a01aa02bc43b1705005e02b8017009e0bba02bcec5009e015c22b8ee3002a112a02bc08900ae0ea47704057809e015a044c0a900b7022402d40a9809e112c73640a7866e00d2052c0330042094410483030645000e0018a4c8143000c4c8409f800606aa04ec00310c500064bd80008137000c47340998006297204bc00310c902466fe8000811f0ddc000408d899a0002045c4b90001022625a8000810f0dd4000408580062baa041c00315e50206001890480ff000c47d407d80062ada03dc003156901e60018afe80ef000c484407180061e6a036c00315e101ae0018afa80d3000c4fa406780061d8a032c00313f1018e001890280bf000c483405d899e000202dc4d10001016600189f080af000c577405580062762026c00314ad01060018a58807b000c473907100e623ea01dc05f027d00de00180f2806b000c047402580060512011c36f0001005e000801704d2009420b8035022e3a1c79881250076008c0208da10c06379201ac003002e1e62012c0030ef2005e0018001006a368400b84b9083207240268d131caa300c0698ee706ee0dd407981ab21a2038c7638e6b1bca027c01280371dba104420b805b027e07fc003875321020614103807d01ee3a1a01bc0351b42395406982611dcd00d67eb8e271caa034413b8ee6802f000c0008d1300aa005c079803d1bca00d40128455081a050c00380591d8e00dc02b4059800600040d38fab01ca300a02bcde51d8e06140364035800606ac7638037006900f600180f301c6300a01ace550002034c773836f006900de02a9081029a180474340358006236200bc00106ee3b9c00b8e271caa034c7eb8da0802f034472a401383c6000e0008003099e)) (q (ReplayFast.packedGroup 4 0x160098009000e002c0078001004a004403a807b001a001404140138012001c026401189a60132007c00700120272005c009220e001e0008025000e045c67c85dd0bb6003c05580b1000e0ee40e1806f0952002c17b84f2801f001c08b83db077237442ed85e30bca16bc2b881c708ea0c5410d82210c4e17a4254800d09c60fac007800b05e631e2007c1b505f213ca005c6270bd2003427183eb07da0b3c029812b012a0912003c04f00050016064800a8007001c18f8005002a0024001828b007a0202001c0030136017c040807f00ee06dc0088dc2800b002400a80070136017c0408a0900ed000e0128001800200cc0028323092a07bc004804f00520054010804d0082000c04c800b069200d2006c4430876013c03c4005800a013c0148233044e08c400a8257003200342288021001600dc89a802900660c94243804f05de125400a802f2166018404f800703be03fc6fb800f00720074009841d0035003e00f827b001e005c74c80a31b1d007e6d88efb0d1e38e477f8e651da2024c013802c803b01141d0839b00ad006e01083a107362e0200cc0330795005e08b8030802735ec6c380d11b5d000602e8000800b000401482270186002418e8047002a023401d8005002632440ef40078026000600a80010046001c04581d50002) (ReplayFast.packedGroup 1 0x1200040028015008201cc04b4001800e002c0008455004a001400a800300fa05b405780708017001400a804f00d5001e002801500d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25430 : (runProg 6 (evenMask 217) (s25430,get4 s25430 0) p25430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h63 h64 h76 h79 h80 h84 h90 h100 h109 h116 h117 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s25430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z1666 1),(R Z5456 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2656,Z6006,Z2656,Z2656⟩,⟨Z3829,(R Z7057 u77 77),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5017 u14 14) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),(R Z5553 u29 29),(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,⟨(R u121 Z2953 121),(R Z6252 u77 77),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4215 u22 22),Z7517,(R Z4215 u22 22),(R Z4215 u22 22)⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2112 121),(R (R Z5648 u32 32) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,(R Z6524 u111 111),Z3351,Z3351⟩,(R Z4659 u117 117)⟩,⟨⟨(R Z1128 u94 94),(R (R (R Z5227 u22 22) u29 29) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5798 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,(R Z6753 u75 75),Z3613,Z3613⟩,(R (R (R Z4818 u29 29) u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4930 u14 14) u22 22),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1732,Z5474,Z1732,Z1732⟩,⟨(R (R Z2740 u54 54) u61 61),Z6058,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,(R (R Z7128 u28 28) u95 95),Z3875,Z3875⟩⟩,⟨⟨(R u65 Z421 65),(R Z5036 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1953,(R (R Z5573 u29 29) u117 117),Z1953,Z1953⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6374,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4397 u29 29),Z7581,(R Z4397 u29 29),(R Z4397 u29 29)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5149 u84 84) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2177,Z5732,Z2177,Z2177⟩,⟨Z3388,(R Z6572 u95 95),Z3388,Z3388⟩,(R (R Z4741 u14 14) u76 76)⟩,⟨⟨(R (R Z1206 u22 22) u32 32),(R (R Z5260 u22 22) u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u63 Z2413 63),(R Z5821 u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3690,(R Z6843 u28 28),Z3690,Z3690⟩,(R (R Z4836 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4963 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1765,(R Z5499 u117 117),Z1765,Z1765⟩,⟨(R u63 Z2834 63),Z6118,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7211 u75 75),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5059 u22 22) u29 29) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z5609 u32 32) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),(R Z6416 u95 95),(R Z3069 u127 127),(R Z3069 u127 127)⟩,⟨Z4531,Z7674,Z4531,Z4531⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5168 u84 84) u109 109) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2236 u111 111),Z5756,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3446,Z6636,Z3446,Z3446⟩,(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5286 u22 22) u109 109),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u57 Z2518 57),(R Z5847 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R Z6892 u95 95),Z3735,Z3735⟩,(R Z4865 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z4984 u14 14) u32 32),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5532 u29 29),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2911 116),(R (R Z6194 u28 28) u75 75),(R u116 Z2911 116),(R u116 Z2911 116)⟩,⟨(R (R Z4123 u22 22) u84 84),(R (R Z7287 u75 75) u111 111),(R (R Z4123 u22 22) u84 84),(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R Z5096 u84 84),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R Z2052 u36 36),(R (R Z5627 u32 32) u109 109),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3231 63),Z6468,(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨Z4595,(R (R Z7751 u28 28) u111 111),Z4595,Z4595⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5190 u84 84),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2261,(R Z5775 u117 117),Z2261,Z2261⟩,⟨Z3546,Z6700,Z3546,Z3546⟩,(R (R Z4799 u29 29) u76 76)⟩,⟨⟨Z1427,(R Z5424 u29 29),Z1427,Z1427⟩,⟨(R u116 Z2602 116),(R Z5964 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3780,(R Z6993 u28 28),Z3780,Z3780⟩,(R Z4884 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4913 u14 14) u84 84) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z1689 65),(R Z5460 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),Z6014,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3835,Z7091,Z3835,Z3835⟩⟩,⟨⟨(R u7 Z316 7),(R Z5022 u14 14),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z5557 u29 29),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6268 u77 77),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4239 u22 22) u117 117),(R Z7527 u28 28),(R (R Z4239 u22 22) u117 117),(R (R Z4239 u22 22) u117 117)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2136,(R Z5713 u117 117),Z2136,Z2136⟩,⟨Z3357,(R (R Z6536 u28 28) u95 95),Z3357,Z3357⟩,(R Z4679 u117 117)⟩,⟨⟨(R u7 Z1139 7),(R (R (R Z5231 u22 22) u29 29) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2321 u61 61),(R Z5803 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3635,(R Z6796 u28 28),Z3635,Z3635⟩,(R (R (R Z4822 u29 29) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4934 u14 14) u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u100 Z1741 100),Z5479,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u126 Z2809 126),(R Z6068 u95 95),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3883,(R Z7133 u28 28),Z3883,Z3883⟩⟩,⟨⟨(R u26 Z443 26),(R Z5040 u14 14),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1962,(R (R Z5581 u29 29) u117 117),Z1962,Z1962⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6386,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4431 u32 32),(R Z7590 u28 28),(R Z4431 u32 32),(R Z4431 u32 32)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2187,Z5736,Z2187,Z2187⟩,⟨Z3415,(R Z6584 u95 95),Z3415,Z3415⟩,(R (R Z4745 u14 14) u76 76)⟩,⟨⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5270 u22 22),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2459,(R Z5826 u109 109),Z2459,Z2459⟩,⟨Z3708,Z6864,Z3708,Z3708⟩,(R Z4852 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4969 u14 14) u29 29),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1789 u36 36),(R Z5504 u117 117),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2842 63),Z6142,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4039 u76 76),(R Z7222 u75 75),(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z5064 u22 22) u84 84),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u7 Z1990 7),(R (R Z5613 u32 32) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6426,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4553,(R Z7693 u28 28),Z4553,Z4553⟩⟩,⟨⟨Z973,(R Z5173 u84 84),Z973,Z973⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z5761 u109 109),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨Z3500,Z6650,Z3500,Z3500⟩,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z1341,(R Z5292 u22 22),Z1341,Z1341⟩,⟨(R u57 Z2525 57),Z5854,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3754,Z6897,Z3754,Z3754⟩,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4988 u14 14) u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u100 Z1857 100),(R (R Z5538 u29 29) u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2928 u128 128),(R Z6204 u75 75),(R Z2928 u128 128),(R Z2928 u128 128)⟩,⟨(R Z4145 u84 84),(R (R Z7322 u28 28) u77 77),(R Z4145 u84 84),(R Z4145 u84 84)⟩⟩,⟨⟨Z696,(R (R Z5104 u29 29) u84 84),Z696,Z696⟩,⟨(R u100 Z2068 100),(R Z5632 u32 32),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z3318,Z6492,Z3318,Z3318⟩,⟨Z4615,(R (R Z7760 u28 28) u111 111),Z4615,Z4615⟩⟩,⟨⟨Z1106,(R Z5212 u22 22),Z1106,Z1106⟩,⟨(R u100 Z2270 100),Z5780,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3563,Z6725,Z3563,Z3563⟩,(R Z4804 u76 76)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5432 u32 32),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2632,Z5978,Z2632,Z2632⟩,⟨Z3786,(R Z7024 u111 111),Z3786,Z3786⟩,(R Z4889 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4917 u14 14) u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z1701 65),(R Z5465 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6026,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3858,(R Z7097 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u7 Z338 7),(R Z5026 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1931,(R (R (R Z5562 u29 29) u109 109) u117 117),Z1931,Z1931⟩,⟨(R u121 Z2961 121),(R (R Z6284 u77 77) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4325,(R Z7549 u111 111),Z4325,Z4325⟩⟩,⟨⟨Z859,(R (R Z5140 u84 84) u109 109),Z859,Z859⟩,⟨(R (R Z2157 u46 46) u58 58),Z5719,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3375,(R Z6550 u28 28),Z3375,Z3375⟩,Z4703⟩,⟨⟨(R u7 Z1146 7),(R (R Z5238 u22 22) u32 32),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2391 126),Z5808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,(R Z6808 u28 28),Z3645,Z3645⟩,(R (R Z4828 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4955 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u100 Z1752 100),(R Z5486 u109 109),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u126 Z2816 126),Z6082,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3989 u76 76),Z7159,(R Z3989 u76 76),(R Z3989 u76 76)⟩⟩,⟨⟨(R u26 Z460 26),(R Z5045 u14 14),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1968,(R (R Z5600 u32 32) u109 109),Z1968,Z1968⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4445 u32 32),(R (R Z7594 u28 28) u111 111),(R Z4445 u32 32),(R Z4445 u32 32)⟩⟩,⟨⟨Z935,(R Z5158 u84 84),Z935,Z935⟩,⟨Z2194,(R Z5743 u117 117),Z2194,Z2194⟩,⟨Z3428,(R Z6600 u95 95),Z3428,Z3428⟩,(R (R Z4749 u14 14) u76 76)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z5275 u22 22),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u80 Z2495 80),(R (R Z5833 u109 109) u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3715,(R Z6882 u111 111),Z3715,Z3715⟩,(R Z4856 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4973 u14 14) u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5512 u29 29) u32 32),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6166,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨(R (R Z4055 u14 14) u22 22),(R Z7244 u75 75),(R (R Z4055 u14 14) u22 22),(R (R Z4055 u14 14) u22 22)⟩⟩,⟨⟨Z550,(R (R (R Z5069 u22 22) u84 84) u117 117),Z550,Z550⟩,⟨(R u7 Z1996 7),(R Z5618 u32 32),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3120 u128 128),(R Z6438 u111 111),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨Z4563,(R Z7731 u111 111),Z4563,Z4563⟩⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5178 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2245,(R Z5765 u109 109),Z2245,Z2245⟩,⟨Z3509,Z6670,Z3509,Z3509⟩,(R (R (R Z4771 u22 22) u32 32) u76 76)⟩,⟨⟨(R Z1365 u28 28),(R Z5300 u22 22),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R Z5864 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3759,Z6953,Z3759,Z3759⟩,(R Z4874 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z5007 u14 14),Z290,Z290⟩,⟨(R u116 (R u100 Z1861 100) 116),(R (R Z5543 u29 29) u109 109),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u57 Z2945 57),(R Z6216 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4155 u84 84),Z7497,(R Z4155 u84 84),(R Z4155 u84 84)⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5109 u29 29) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2083,(R Z5638 u32 32),Z2083,Z2083⟩,⟨Z3323,Z6502,Z3323,Z3323⟩,⟨(R (R Z4635 u109 109) u117 117),Z7808,(R (R Z4635 u109 109) u117 117),(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨Z1114,(R Z5216 u22 22),Z1114,Z1114⟩,⟨(R u100 Z2279 100),Z5786,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,Z6735,Z3570,Z3570⟩,(R Z4808 u76 76)⟩,⟨⟨(R (R (R Z1497 u77 77) u94 94) u95 95),(R Z5436 u32 32),(R (R (R Z1497 u77 77) u94 94) u95 95),(R (R (R Z1497 u77 77) u94 94) u95 95)⟩,⟨(R Z2638 u52 52),Z5988,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3803,(R Z7041 u75 75),Z3803,Z3803⟩,(R Z4895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1718,(R Z5469 u117 117),Z1718,Z1718⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6040 u77 77),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3862,Z7103,Z3862,Z3862⟩⟩,⟨⟨Z387,(R (R Z5031 u14 14) u109 109),Z387,Z387⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5567 u29 29),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6362 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4343,(R Z7561 u111 111),Z4343,Z4343⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z5144 u84 84) u117 117),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2166,(R Z5726 u109 109),Z2166,Z2166⟩,⟨Z3382,(R (R Z6560 u28 28) u111 111),Z3382,Z3382⟩,(R (R (R Z4734 u14 14) u22 22) u76 76)⟩,⟨⟨Z1189,(R (R Z5242 u22 22) u32 32),Z1189,Z1189⟩,⟨Z2402,(R Z5817 u109 109),Z2402,Z2402⟩,⟨Z3671,(R Z6829 u28 28),Z3671,Z3671⟩,(R (R Z4832 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4959 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1756,Z5491,Z1756,Z1756⟩,⟨(R u63 Z2827 63),(R Z6102 u75 75),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R (R Z3997 u32 32) u76 76),(R Z7171 u111 111),(R (R Z3997 u32 32) u76 76),(R (R Z3997 u32 32) u76 76)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5051 u14 14) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1973,(R (R Z5604 u32 32) u117 117),Z1973,Z1973⟩,⟨(R u121 Z3048 121),Z6408,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4459 u32 32),Z7614,(R Z4459 u32 32),(R Z4459 u32 32)⟩⟩,⟨⟨Z943,(R Z5162 u84 84),Z943,Z943⟩,⟨Z2204,Z5750,Z2204,Z2204⟩,⟨Z3439,(R Z6618 u111 111),Z3439,Z3439⟩,(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u121 Z1276 121),(R Z5280 u22 22),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2509 57),Z5840,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3724,Z6888,Z3724,Z3724⟩,(R Z4861 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R Z4977 u14 14) u29 29),Z162,Z162⟩,⟨(R u100 Z1848 100),(R (R Z5516 u29 29) u32 32),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6182 u75 75),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4099 u14 14),(R (R (R Z7254 u28 28) u75 75) u111 111),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5089 u32 32) u84 84),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z2038,(R Z5622 u32 32),Z2038,Z2038⟩,⟨(R u126 Z3204 126),Z6450,(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4575 u117 117),(R Z7742 u28 28),(R Z4575 u117 117),(R Z4575 u117 117)⟩⟩,⟨⟨(R Z1049 u29 29),(R (R Z5183 u84 84) u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2252,(R Z5770 u117 117),Z2252,Z2252⟩,⟨Z3519,Z6688,Z3519,Z3519⟩,(R (R Z4777 u22 22) u76 76)⟩,⟨⟨(R (R Z1390 u75 75) u95 95),(R (R Z5418 u29 29) u32 32),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5956,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3763,Z6967,Z3763,Z3763⟩,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5013 u14 14) u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u100 Z1866 100),(R Z5548 u29 29),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2949 121),(R Z6232 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4201 u22 22) u32 32),Z7508,(R (R Z4201 u22 22) u32 32),(R (R Z4201 u22 22) u32 32)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5113 u29 29) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u57 Z2093 57),(R (R Z5643 u32 32) u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3335,Z6512,Z3335,Z3335⟩,⟨Z4651,Z7823,Z4651,Z4651⟩⟩,⟨⟨(R Z1123 u94 94),(R (R (R Z5222 u22 22) u29 29) u32 32),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2291 u76 76),(R Z5793 u109 109),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3579,(R Z6745 u111 111),Z3579,Z3579⟩,(R (R (R Z4813 u29 29) u32 32) u76 76)⟩,⟨⟨(R u80 Z1649 80),(R Z5440 u32 32),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2645 116),(R Z5996 u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3823,(R Z7049 u75 75),Z3823,Z3823⟩,(R Z4901 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4910 u14 14) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6008,Z2658,Z2658⟩,⟨Z3830,Z7082,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z305 7),(R Z5018 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5554 u29 29),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2954 121),(R (R Z6254 u28 28) u77 77),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4223 u22 22) u109 109),Z7518,(R (R Z4223 u22 22) u109 109),(R (R Z4223 u22 22) u109 109)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5120 u32 32) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),(R Z5709 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,Z6530,Z3352,Z3352⟩,Z4663⟩,⟨⟨(R u7 Z1132 7),(R (R Z5228 u22 22) u29 29),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5799,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R (R Z6754 u28 28) u75 75),Z3620,Z3620⟩,(R (R Z4819 u29 29) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4931 u14 14) u22 22),Z35,Z35⟩,⟨(R Z1734 u36 36),Z5475,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6060,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3880,(R Z7129 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u65 Z422 65),(R Z5037 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1954,(R Z5574 u29 29),Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6378,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4399 u29 29),Z7584,(R Z4399 u29 29),(R Z4399 u29 29)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5150 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2183,Z5733,Z2183,Z2183⟩,⟨Z3390,(R Z6574 u95 95),Z3390,Z3390⟩,(R (R Z4742 u14 14) u76 76)⟩,⟨⟨(R Z1207 u32 32),(R Z5261 u22 22),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u63 Z2415 63),(R Z5823 u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3691,(R Z6844 u28 28),Z3691,Z3691⟩,(R Z4849 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4964 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1782,Z5500,Z1782,Z1782⟩,⟨(R u63 Z2836 63),Z6126,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4023 u76 76),(R (R Z7212 u75 75) u111 111),(R Z4023 u76 76),(R Z4023 u76 76)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u7 Z1984 7),(R Z5610 u32 32),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6418,Z3071,Z3071⟩,⟨(R Z4537 u117 117),(R Z7675 u111 111),(R Z4537 u117 117),(R Z4537 u117 117)⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5169 u84 84) u109 109),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R (R Z2237 u75 75) u111 111),(R Z5757 u117 117),(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨Z3447,Z6638,Z3447,Z3447⟩,(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5287 u22 22) u109 109),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R u57 Z2521 57),(R Z5848 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3737,Z6893,Z3737,Z3737⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4985 u14 14) u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u100 Z1853 100),(R Z5533 u29 29),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2914,(R (R Z6196 u28 28) u75 75),Z2914,Z2914⟩,⟨(R Z4129 u84 84),(R Z7289 u75 75),(R Z4129 u84 84),(R Z4129 u84 84)⟩⟩,⟨⟨(R u80 Z689 80),(R Z5097 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z2053 u36 36),(R (R (R Z5628 u32 32) u109 109) u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6472,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R Z4607 u117 117),(R Z7753 u28 28),(R Z4607 u117 117),(R Z4607 u117 117)⟩⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R Z5208 u22 22) u29 29),(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2264 u36 36),Z5776,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3547,(R Z6706 u111 111),Z3547,Z3547⟩,(R (R Z4800 u32 32) u76 76)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5426 u29 29),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2611,(R Z5968 u77 77),Z2611,Z2611⟩,⟨Z3782,(R Z6995 u28 28),Z3782,Z3782⟩,(R (R Z4885 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4914 u14 14) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z1692 65),Z5461,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6016,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3837,(R Z7092 u111 111),Z3837,Z3837⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z5023 u14 14),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1924,(R (R Z5559 u29 29) u109 109),Z1924,Z1924⟩,⟨(R u121 Z2958 121),(R Z6272 u77 77),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4243 u22 22),(R (R Z7528 u28 28) u111 111),(R Z4243 u22 22),(R Z4243 u22 22)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5124 u32 32) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2140,Z5714,Z2140,Z2140⟩,⟨Z3359,(R Z6538 u28 28),Z3359,Z3359⟩,Z4683⟩,⟨⟨(R u7 Z1141 7),(R (R Z5232 u22 22) u29 29),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2386 126),Z5804,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3641,Z6799,Z3641,Z3641⟩,(R (R Z4823 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4935 u14 14) u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1743,(R Z5481 u109 109),Z1743,Z1743⟩,⟨(R u126 Z2812 126),Z6074,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3884,(R (R Z7134 u28 28) u111 111),Z3884,Z3884⟩⟩,⟨⟨(R u26 Z450 26),(R Z5042 u14 14),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1963,(R (R Z5582 u29 29) u117 117),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6390 u111 111),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4437 u32 32) u109 109),(R Z7591 u28 28),(R (R Z4437 u32 32) u109 109),(R (R Z4437 u32 32) u109 109)⟩⟩,⟨⟨Z921,(R Z5154 u84 84),Z921,Z921⟩,⟨Z2188,Z5738,Z2188,Z2188⟩,⟨Z3422,(R Z6586 u95 95),Z3422,Z3422⟩,(R (R Z4746 u14 14) u76 76)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5271 u22 22),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3710,Z6874,Z3710,Z3710⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R Z4970 u14 14) u29 29),Z87,Z87⟩,⟨(R Z1790 u36 36),Z5506,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6150,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4043 u76 76),(R Z7223 u75 75),(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z5065 u22 22) u84 84) u109 109),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u7 Z1992 7),(R Z5614 u32 32),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6428,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4555,(R (R Z7694 u28 28) u111 111),Z4555,Z4555⟩⟩,⟨⟨Z976,(R (R Z5174 u84 84) u117 117),Z976,Z976⟩,⟨(R (R Z2241 u75 75) u111 111),(R Z5762 u109 109),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨Z3501,Z6652,Z3501,Z3501⟩,(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z1358,(R (R Z5294 u22 22) u117 117),Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R Z5857 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,(R Z6898 u111 111),Z3756,Z3756⟩,(R Z4871 u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4989 u14 14) u32 32),Z247,Z247⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5539 u29 29),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u57 Z2939 57),(R Z6206 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4147 u84 84),(R (R Z7357 u28 28) u77 77),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z5105 u29 29) u84 84),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨Z2070,(R Z5633 u32 32),Z2070,Z2070⟩,⟨Z3319,(R Z6494 u28 28),Z3319,Z3319⟩,⟨(R Z4623 u109 109),(R (R Z7763 u28 28) u111 111),(R Z4623 u109 109),(R Z4623 u109 109)⟩⟩,⟨⟨Z1108,(R Z5213 u22 22),Z1108,Z1108⟩,⟨Z2271,Z5781,Z2271,Z2271⟩,⟨Z3564,Z6726,Z3564,Z3564⟩,(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R Z5433 u32 32),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2634 u52 52),Z5980,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3787,Z7027,Z3787,Z3787⟩,(R (R Z4890 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4918 u14 14) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2703 116),Z6028,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3859,Z7099,Z3859,Z3859⟩⟩,⟨⟨(R u7 Z340 7),(R Z5027 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1937,(R (R Z5563 u29 29) u109 109),Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R Z6292 u77 77),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4331,(R Z7554 u111 111),Z4331,Z4331⟩⟩,⟨⟨Z864,(R Z5141 u84 84),Z864,Z864⟩,⟨(R (R Z2159 u46 46) u58 58),Z5720,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3376,(R Z6552 u28 28),Z3376,Z3376⟩,(R Z4709 u117 117)⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z5239 u22 22) u32 32) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2393 126),Z5809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,Z6811,Z3647,Z3647⟩,(R (R Z4829 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4956 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u100 Z1753 100),Z5488,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u126 Z2818 126),(R Z6092 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3991 u76 76),Z7163,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z5047 u14 14) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1969,(R Z5601 u32 32),Z1969,Z1969⟩,⟨(R u57 Z3034 57),Z6402,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4447 u32 32),(R Z7596 u28 28),(R Z4447 u32 32),(R Z4447 u32 32)⟩⟩,⟨⟨Z938,(R Z5159 u84 84),Z938,Z938⟩,⟨Z2196,Z5744,Z2196,Z2196⟩,⟨Z3430,Z6602,Z3430,Z3430⟩,(R (R (R Z4751 u22 22) u76 76) u84 84)⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5277 u22 22) u109 109),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u80 Z2498 80),(R Z5835 u109 109),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3716,(R Z6884 u75 75),Z3716,Z3716⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4974 u14 14) u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u100 Z1845 100),(R (R (R Z5513 u29 29) u32 32) u109 109),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z6172 u75 75) u77 77),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R Z4071 u14 14) u32 32),(R (R (R Z7248 u28 28) u75 75) u95 95),(R (R Z4071 u14 14) u32 32),(R (R Z4071 u14 14) u32 32)⟩⟩,⟨⟨Z555,(R (R Z5070 u22 22) u84 84),Z555,Z555⟩,⟨(R u7 Z1997 7),(R Z5619 u32 32),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6440 u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4567,(R (R Z7734 u28 28) u95 95),Z4567,Z4567⟩⟩,⟨⟨Z1023,(R (R Z5179 u84 84) u117 117),Z1023,Z1023⟩,⟨Z2246,(R Z5766 u109 109),Z2246,Z2246⟩,⟨Z3512,Z6672,Z3512,Z3512⟩,(R (R Z4773 u22 22) u76 76)⟩,⟨⟨Z1369,(R Z5301 u22 22),Z1369,Z1369⟩,⟨(R u121 Z2548 121),Z5866,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3760,Z6955,Z3760,Z3760⟩,(R (R Z4876 u76 76) u109 109)⟩⟩,⟨⟨⟨Z291,(R (R Z5008 u14 14) u117 117),Z291,Z291⟩,⟨(R u100 Z1862 100),(R Z5544 u29 29),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2946 57),(R Z6218 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4161 u84 84),Z7501,(R Z4161 u84 84),(R Z4161 u84 84)⟩⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R (R Z5110 u29 29) u84 84),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,⟨(R u57 Z2086 57),(R (R Z5639 u32 32) u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3325,Z6506,Z3325,Z3325⟩,⟨(R Z4639 u109 109),Z7818,(R Z4639 u109 109),(R Z4639 u109 109)⟩⟩,⟨⟨Z1115,(R Z5217 u22 22),Z1115,Z1115⟩,⟨Z2280,(R Z5790 u109 109),Z2280,Z2280⟩,⟨Z3572,Z6737,Z3572,Z3572⟩,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R (R Z1498 u77 77) u94 94),(R Z5437 u32 32),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨(R u116 Z2640 116),(R Z5990 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3805,(R Z7042 u75 75),Z3805,Z3805⟩,(R Z4896 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4924 u14 14) u22 22) u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1720,Z5470,Z1720,Z1720⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6046,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3863,(R Z7104 u111 111),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5568 u29 29) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6366 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4371 u29 29) u32 32),Z7563,(R (R Z4371 u29 29) u32 32),(R (R Z4371 u29 29) u32 32)⟩⟩,⟨⟨(R Z887 u22 22),(R Z5145 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2167,(R Z5727 u109 109),Z2167,Z2167⟩,⟨Z3384,(R Z6566 u28 28),Z3384,Z3384⟩,(R (R Z4736 u14 14) u76 76)⟩,⟨⟨Z1201,(R (R (R Z5243 u22 22) u32 32) u117 117),Z1201,Z1201⟩,⟨(R u63 Z2404 63),(R Z5818 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3675,Z6832,Z3675,Z3675⟩,(R (R Z4833 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4960 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1757,Z5492,Z1757,Z1757⟩,⟨(R u63 Z2830 63),(R Z6104 u75 75),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨(R Z4007 u76 76),(R Z7202 u75 75),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5052 u14 14) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1974,(R Z5605 u32 32),Z1974,Z1974⟩,⟨(R u121 Z3058 121),(R Z6410 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,⟨(R Z4463 u32 32),Z7623,(R Z4463 u32 32),(R Z4463 u32 32)⟩⟩,⟨⟨Z958,(R Z5163 u84 84),Z958,Z958⟩,⟨Z2207,(R Z5753 u109 109),Z2207,Z2207⟩,⟨Z3441,Z6626,Z3441,Z3441⟩,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u121 Z1277 121),(R Z5282 u22 22),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2512 57),Z5841,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3729,Z6889,Z3729,Z3729⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4981 u14 14) u32 32),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u100 Z1849 100),(R (R (R Z5517 u29 29) u32 32) u117 117),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6184 u75 75),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4103 u14 14),(R (R Z7256 u28 28) u75 75),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5091 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z2044,(R Z5623 u32 32),Z2044,Z2044⟩,⟨(R u126 Z3205 126),Z6452,(R u126 Z3205 126),(R u126 Z3205 126)⟩,⟨Z4579,(R Z7743 u28 28),Z4579,Z4579⟩⟩,⟨⟨Z1054,(R Z5184 u84 84),Z1054,Z1054⟩,⟨Z2254,Z5771,Z2254,Z2254⟩,⟨Z3521,(R Z6690 u111 111),Z3521,Z3521⟩,(R (R Z4778 u22 22) u76 76)⟩,⟨⟨(R Z1391 u75 75),(R Z5420 u29 29),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5958,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z6976,Z3775,Z3775⟩,(R (R Z4880 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z5014 u14 14),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1871,(R Z5549 u29 29),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6240 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4203 u22 22) u32 32),(R Z7512 u28 28),(R (R Z4203 u22 22) u32 32),(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5116 u32 32) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2095 57),(R Z5644 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z6514,Z3337,Z3337⟩,⟨Z4653,(R Z7831 u111 111),Z4653,Z4653⟩⟩,⟨⟨(R Z1124 u94 94),(R (R Z5224 u22 22) u29 29),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2306,(R Z5794 u109 109),Z2306,Z2306⟩,⟨Z3609,Z6747,Z3609,Z3609⟩,(R (R Z4815 u29 29) u76 76)⟩,⟨⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5441 u32 32),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2646 116),Z5998,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3826,(R (R Z7050 u75 75) u111 111),Z3826,Z3826⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4911 u14 14) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z1675 1),Z5458,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2665,Z6010,Z2665,Z2665⟩,⟨Z3831,Z7084,Z3831,Z3831⟩⟩,⟨⟨(R u7 Z309 7),(R Z5019 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R Z5555 u29 29) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2955 121),(R (R Z6256 u28 28) u77 77),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4227 u22 22),(R (R Z7522 u28 28) u95 95),(R Z4227 u22 22),(R Z4227 u22 22)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5121 u32 32) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z5711,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,Z6532,Z3353,Z3353⟩,Z4667⟩,⟨⟨(R u7 Z1135 7),(R (R Z5229 u22 22) u29 29),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5800,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3632,(R Z6757 u75 75),Z3632,Z3632⟩,(R (R Z4820 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4932 u14 14) u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1735 u36 36),Z5476,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6062 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3881,(R Z7130 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z5038 u14 14) u117 117),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,⟨Z1957,(R (R Z5577 u29 29) u117 117),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z6380,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4407 u29 29) u117 117),(R (R Z7588 u28 28) u95 95),(R (R Z4407 u29 29) u117 117),(R (R Z4407 u29 29) u117 117)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5151 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2185,(R Z5734 u117 117),Z2185,Z2185⟩,⟨Z3412,(R Z6576 u95 95),Z3412,Z3412⟩,(R (R (R Z4743 u14 14) u76 76) u109 109)⟩,⟨⟨Z1223,(R Z5268 u22 22),Z1223,Z1223⟩,⟨(R Z2423 u15 15),(R (R Z5824 u109 109) u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3696,(R Z6847 u28 28),Z3696,Z3696⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4966 u14 14) u29 29) u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1787 u36 36),Z5501,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2837,(R Z6130 u28 28),Z2837,Z2837⟩,⟨(R Z4027 u76 76),(R Z7216 u75 75),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨Z503,(R (R Z5062 u22 22) u84 84),Z503,Z503⟩,⟨(R u7 Z1986 7),(R Z5611 u32 32),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6422,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4539 u117 117),(R Z7690 u28 28),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5170 u84 84) u109 109),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z2238 u75 75) u111 111),Z5758,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨Z3495,(R Z6642 u111 111),Z3495,Z3495⟩,(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5288 u22 22) u109 109) u117 117),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u57 Z2522 57),Z5850,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3738,Z6894,Z3738,Z3738⟩,(R (R Z4868 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4986 u14 14) u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5536 u29 29),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2916 116),(R (R Z6200 u75 75) u95 95),(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨(R (R Z4137 u32 32) u84 84),(R (R Z7291 u75 75) u111 111),(R (R Z4137 u32 32) u84 84),(R (R Z4137 u32 32) u84 84)⟩⟩,⟨⟨(R u80 Z691 80),(R Z5099 u84 84),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R Z2055 u36 36),(R (R Z5629 u32 32) u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6476,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨Z4609,(R Z7754 u28 28),Z4609,Z4609⟩⟩,⟨⟨Z1103,(R (R Z5209 u22 22) u32 32),Z1103,Z1103⟩,⟨(R Z2267 u36 36),Z5777,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3550,(R Z6708 u111 111),Z3550,Z3550⟩,(R Z4802 u76 76)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5427 u29 29) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2613,Z5974,Z2613,Z2613⟩,⟨Z3783,(R Z6996 u28 28),Z3783,Z3783⟩,(R Z4886 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4915 u14 14) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2697 116),(R Z6018 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3840,Z7094,Z3840,Z3840⟩⟩,⟨⟨(R u7 Z335 7),(R Z5024 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1925,(R (R Z5560 u29 29) u109 109),Z1925,Z1925⟩,⟨(R u121 Z2959 121),(R Z6276 u77 77),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4247 u22 22),(R Z7535 u95 95),(R Z4247 u22 22),(R Z4247 u22 22)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5138 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2145,Z5715,Z2145,Z2145⟩,⟨Z3372,(R Z6542 u28 28),Z3372,Z3372⟩,(R Z4695 u117 117)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5233 u22 22) u29 29),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2388 126),Z5805,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3642,Z6802,Z3642,Z3642⟩,(R (R Z4824 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4952 u14 14) u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u100 Z1749 100),(R Z5482 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u126 Z2813 126),Z6076,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3885,(R Z7136 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R u26 Z454 26),(R (R Z5043 u14 14) u117 117),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨Z1965,(R Z5584 u29 29),Z1965,Z1965⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6392 u111 111),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R (R Z4439 u32 32) u109 109),(R Z7592 u28 28),(R (R Z4439 u32 32) u109 109),(R (R Z4439 u32 32) u109 109)⟩⟩,⟨⟨Z926,(R Z5155 u84 84),Z926,Z926⟩,⟨Z2189,(R Z5739 u117 117),Z2189,Z2189⟩,⟨Z3425,(R Z6588 u95 95),Z3425,Z3425⟩,(R (R (R Z4747 u14 14) u76 76) u117 117)⟩,⟨⟨(R (R Z1234 u72 72) u84 84),(R (R Z5273 u22 22) u117 117),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5829 u109 109),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3712,(R Z6878 u111 111),Z3712,Z3712⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4971 u14 14) u29 29) u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1791,(R (R Z5510 u29 29) u32 32),Z1791,Z1791⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6154,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨(R (R Z4049 u14 14) u84 84),(R Z7234 u75 75),(R (R Z4049 u14 14) u84 84),(R (R Z4049 u14 14) u84 84)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z5066 u22 22) u84 84),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u7 Z1993 7),(R Z5615 u32 32),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3106 116),Z6430,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R Z4559 u109 109),(R Z7696 u28 28),(R Z4559 u109 109),(R Z4559 u109 109)⟩⟩,⟨⟨Z982,(R Z5175 u84 84),Z982,Z982⟩,⟨Z2242,(R Z5763 u109 109),Z2242,Z2242⟩,⟨Z3505,Z6654,Z3505,Z3505⟩,(R (R Z4769 u22 22) u76 76)⟩,⟨⟨(R Z1363 u28 28),(R Z5296 u22 22),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2541 121),Z5860,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,Z6900,Z3757,Z3757⟩,(R (R Z4872 u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5002 u14 14),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u100 Z1859 100),(R Z5540 u29 29),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2940 57),(R Z6208 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4149 u84 84),(R Z7491 u28 28),(R Z4149 u84 84),(R Z4149 u84 84)⟩⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R (R Z5106 u29 29) u84 84),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨(R u100 Z2073 100),(R (R Z5634 u32 32) u117 117),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3321,(R Z6498 u95 95),Z3321,Z3321⟩,⟨(R Z4627 u109 109),(R Z7765 u28 28),(R Z4627 u109 109),(R Z4627 u109 109)⟩⟩,⟨⟨Z1109,(R (R Z5214 u22 22) u109 109),Z1109,Z1109⟩,⟨(R u100 Z2273 100),(R Z5783 u117 117),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3568,(R Z6732 u77 77),Z3568,Z3568⟩,(R Z4806 u76 76)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5434 u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2635 u52 52),Z5982,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3789,(R Z7039 u75 75),Z3789,Z3789⟩,(R Z4891 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4919 u14 14) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6034 u75 75),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3860,Z7100,Z3860,Z3860⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5029 u14 14) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5564 u29 29) u109 109),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6350,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4337 u109 109),Z7557,(R Z4337 u109 109),(R Z4337 u109 109)⟩⟩,⟨⟨(R u26 Z873 26),(R Z5142 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5723,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3378,(R Z6554 u28 28),Z3378,Z3378⟩,(R Z4711 u117 117)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5240 u22 22) u32 32),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2394 126),(R Z5812 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3649,Z6814,Z3649,Z3649⟩,(R (R (R Z4830 u32 32) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4957 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u100 Z1754 100),Z5489,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2825,Z6098,Z2825,Z2825⟩,⟨(R (R Z3993 u29 29) u76 76),(R Z7167 u111 111),(R (R Z3993 u29 29) u76 76),(R (R Z3993 u29 29) u76 76)⟩⟩,⟨⟨Z473,(R Z5048 u14 14),Z473,Z473⟩,⟨Z1971,(R Z5602 u32 32),Z1971,Z1971⟩,⟨(R u121 Z3046 121),Z6404,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4451 u32 32),Z7607,(R Z4451 u32 32),(R Z4451 u32 32)⟩⟩,⟨⟨Z940,(R Z5160 u84 84),Z940,Z940⟩,⟨Z2197,(R Z5747 u117 117),Z2197,Z2197⟩,⟨Z3433,Z6610,Z3433,Z3433⟩,(R (R (R Z4754 u29 29) u76 76) u84 84)⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R Z5278 u22 22),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2501 u111 111) u128 128),Z5838,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3719,(R Z6885 u77 77),Z3719,Z3719⟩,(R Z4859 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4975 u14 14) u29 29) u117 117),Z141,Z141⟩,⟨(R u100 Z1846 100),(R (R Z5514 u29 29) u32 32),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2878,(R Z6178 u75 75),Z2878,Z2878⟩,⟨(R (R Z4091 u14 14) u109 109),(R (R Z7252 u28 28) u75 75),(R (R Z4091 u14 14) u109 109),(R (R Z4091 u14 14) u109 109)⟩⟩,⟨⟨Z561,(R (R Z5071 u22 22) u84 84),Z561,Z561⟩,⟨Z2030,(R Z5620 u32 32),Z2030,Z2030⟩,⟨(R u126 Z3197 126),Z6446,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4571,(R (R Z7737 u28 28) u95 95),Z4571,Z4571⟩⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R Z5180 u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2248,Z5768,Z2248,Z2248⟩,⟨Z3515,(R Z6680 u111 111),Z3515,Z3515⟩,(R (R Z4774 u22 22) u76 76)⟩,⟨⟨(R (R Z1388 u75 75) u95 95),(R (R Z5303 u22 22) u117 117),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨(R Z2556 u117 117),(R Z5869 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3761,(R Z6956 u111 111),Z3761,Z3761⟩,(R (R Z4877 u76 76) u109 109)⟩⟩,⟨⟨⟨Z292,(R Z5010 u14 14),Z292,Z292⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5546 u29 29),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2947 57),(R Z6220 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4177 u84 84),(R Z7503 u95 95),(R Z4177 u84 84),(R Z4177 u84 84)⟩⟩,⟨⟨Z811,(R (R (R Z5111 u29 29) u84 84) u117 117),Z811,Z811⟩,⟨(R u57 Z2089 57),(R Z5640 u32 32),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,Z6508,Z3326,Z3326⟩,⟨(R Z4643 u109 109),(R Z7820 u111 111),(R Z4643 u109 109),(R Z4643 u109 109)⟩⟩,⟨⟨Z1118,(R Z5219 u22 22),Z1118,Z1118⟩,⟨(R u100 Z2282 100),(R Z5791 u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3574,(R Z6738 u28 28),Z3574,Z3574⟩,(R Z4810 u76 76)⟩,⟨⟨(R u63 Z1571 63),(R Z5438 u32 32),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u116 Z2642 116),(R Z5992 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3806,(R (R Z7043 u28 28) u75 75),Z3806,Z3806⟩,(R (R Z4898 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4926 u14 14) u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1729,Z5471,Z1729,Z1729⟩,⟨Z2735,Z6050,Z2735,Z2735⟩,⟨Z3866,Z7114,Z3866,Z3866⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5033 u14 14) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1951,(R Z5569 u29 29),Z1951,Z1951⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6368 u95 95),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4383 u29 29),(R Z7568 u28 28),(R Z4383 u29 29),(R Z4383 u29 29)⟩⟩,⟨⟨Z897,(R Z5146 u84 84),Z897,Z897⟩,⟨Z2171,(R (R Z5728 u109 109) u117 117),Z2171,Z2171⟩,⟨Z3385,(R Z6568 u28 28),Z3385,Z3385⟩,(R (R (R Z4737 u14 14) u29 29) u76 76)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R (R Z5244 u22 22) u32 32),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u63 Z2407 63),(R (R Z5819 u109 109) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3677,Z6835,Z3677,Z3677⟩,(R (R (R Z4834 u32 32) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4961 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨Z2831,(R Z6108 u77 77),Z2831,Z2831⟩,⟨(R Z4011 u76 76),(R Z7204 u75 75),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5054 u14 14),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1975,(R Z5606 u32 32),Z1975,Z1975⟩,⟨(R u121 Z3059 121),(R Z6412 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4523 u109 109),(R Z7627 u111 111),(R Z4523 u109 109),(R Z4523 u109 109)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5165 u84 84) u109 109),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2210,Z5754,Z2210,Z2210⟩,⟨Z3443,Z6632,Z3443,Z3443⟩,(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u121 Z1279 121),(R Z5283 u22 22),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2515 57),(R Z5843 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3732,Z6890,Z3732,Z3732⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4982 u14 14) u32 32),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5518 u29 29) u32 32),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6188 u75 75),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4107 u14 14) u117 117),(R Z7279 u75 75),(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),(R Z5093 u84 84),(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z2046,(R (R Z5625 u32 32) u109 109),Z2046,Z2046⟩,⟨(R u126 Z3207 126),(R Z6454 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,⟨Z4583,(R Z7749 u28 28),Z4583,Z4583⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R Z5187 u84 84) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2255,Z5772,Z2255,Z2255⟩,⟨Z3524,(R Z6692 u111 111),Z3524,Z3524⟩,(R (R Z4781 u22 22) u76 76)⟩,⟨⟨(R (R Z1392 u75 75) u95 95),(R Z5422 u29 29),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5960,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,Z6986,Z3776,Z3776⟩,(R (R Z4881 u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5015 u14 14),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1879,(R (R Z5551 u29 29) u109 109),Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R Z6244 u77 77),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4211 u22 22),(R Z7513 u95 95),(R Z4211 u22 22),(R Z4211 u22 22)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5117 u32 32) u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u57 Z2097 57),(R Z5645 u32 32),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3339,Z6518,Z3339,Z3339⟩,⟨Z4655,(R Z7834 u111 111),Z4655,Z4655⟩⟩,⟨⟨(R Z1126 u94 94),(R (R Z5225 u22 22) u29 29),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2310,Z5796,Z2310,Z2310⟩,⟨Z3610,(R Z6750 u75 75),Z3610,Z3610⟩,(R (R Z4816 u29 29) u76 76)⟩,⟨⟨Z1659,Z5454,Z1659,Z1659⟩,⟨(R u116 Z2649 116),Z6002,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3827,(R Z7052 u75 75),Z3827,Z3827⟩,(R (R Z4906 u14 14) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4912 u14 14) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z1678 1),Z5459,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2693 116),Z6012,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3833,(R Z7086 u95 95),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z5021 u14 14) u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z5556 u29 29),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z6260 u77 77) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4231 u22 22),(R Z7526 u28 28),(R Z4231 u22 22),(R Z4231 u22 22)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5122 u32 32) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2131 u109 109),Z5712,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3355,(R (R Z6534 u28 28) u95 95),Z3355,Z3355⟩,Z4675⟩,⟨⟨(R u7 Z1137 7),(R (R Z5230 u22 22) u29 29),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5802,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3633,(R Z6763 u75 75),Z3633,Z3633⟩,(R (R Z4821 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u100 Z1740 100),Z5478,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6066 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3882,(R Z7132 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z440,(R Z5039 u14 14),Z440,Z440⟩,⟨Z1959,(R Z5578 u29 29),Z1959,Z1959⟩,⟨(R u57 Z3022 57),Z6382,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4429 u32 32),(R Z7589 u28 28),(R Z4429 u32 32),(R Z4429 u32 32)⟩⟩,⟨⟨(R Z915 u90 90),(R Z5152 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2186,Z5735,Z2186,Z2186⟩,⟨Z3413,(R Z6580 u95 95),Z3413,Z3413⟩,(R (R Z4744 u14 14) u76 76)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R Z5269 u22 22) u109 109),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2454,(R Z5825 u109 109),Z2454,Z2454⟩,⟨Z3707,(R Z6852 u95 95),Z3707,Z3707⟩,(R (R Z4851 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4968 u14 14) u29 29),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1788 u36 36),(R Z5503 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2838,(R Z6132 u28 28),Z2838,Z2838⟩,⟨(R Z4031 u76 76),(R (R Z7217 u28 28) u75 75),(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z5063 u22 22) u84 84),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u7 Z1987 7),(R Z5612 u32 32),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6424,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4543,(R Z7692 u28 28),Z4543,Z4543⟩⟩,⟨⟨Z971,(R Z5172 u84 84),Z971,Z971⟩,⟨(R Z2239 u75 75),Z5759,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3498,(R Z6644 u111 111),Z3498,Z3498⟩,(R (R (R Z4764 u76 76) u84 84) u117 117)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5290 u22 22) u109 109),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2524 57),(R Z5853 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3739,Z6896,Z3739,Z3739⟩,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z5537 u29 29),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2923 116),(R Z6202 u75 75),(R u116 Z2923 116),(R u116 Z2923 116)⟩,⟨(R (R Z4139 u32 32) u84 84),(R Z7316 u77 77),(R (R Z4139 u32 32) u84 84),(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z5102 u29 29) u32 32) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u100 Z2067 100),(R (R Z5630 u32 32) u109 109),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3317,(R Z6484 u111 111),Z3317,Z3317⟩,⟨Z4611,(R Z7759 u28 28),Z4611,Z4611⟩⟩,⟨⟨Z1105,(R Z5211 u22 22),Z1105,Z1105⟩,⟨Z2269,(R Z5779 u117 117),Z2269,Z2269⟩,⟨Z3551,Z6713,Z3551,Z3551⟩,(R Z4803 u76 76)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R Z5428 u29 29),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2625,Z5976,Z2625,Z2625⟩,⟨Z3784,Z7023,Z3784,Z3784⟩,(R Z4887 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4916 u14 14) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z1700 65),Z5464,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6020 u111 111),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3854,Z7096,Z3854,Z3854⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5025 u14 14) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1928,(R (R Z5561 u29 29) u109 109),Z1928,Z1928⟩,⟨(R u121 Z2960 121),(R Z6280 u77 77),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4319 u32 32),(R Z7543 u111 111),(R Z4319 u32 32),(R Z4319 u32 32)⟩⟩,⟨⟨(R u65 Z856 65),(R Z5139 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2151,Z5718,Z2151,Z2151⟩,⟨Z3373,(R Z6546 u28 28),Z3373,Z3373⟩,Z4699⟩,⟨⟨(R u7 Z1145 7),(R (R Z5237 u22 22) u32 32),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2390 126),(R Z5807 u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3644,(R Z6803 u111 111),Z3644,Z3644⟩,(R (R Z4827 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4953 u14 14) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u100 Z1750 100),(R Z5485 u109 109),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u126 Z2815 126),Z6080,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3975 u14 14) u76 76),(R Z7155 u111 111),(R (R Z3975 u14 14) u76 76),(R (R Z3975 u14 14) u76 76)⟩⟩,⟨⟨(R u26 Z456 26),(R Z5044 u14 14),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1966,(R Z5599 u32 32),Z1966,Z1966⟩,⟨(R u57 Z3032 57),Z6398,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4443 u32 32),(R Z7593 u28 28),(R Z4443 u32 32),(R Z4443 u32 32)⟩⟩,⟨⟨Z932,(R (R Z5157 u84 84) u109 109),Z932,Z932⟩,⟨Z2191,Z5740,Z2191,Z2191⟩,⟨Z3427,(R (R Z6592 u95 95) u111 111),Z3427,Z3427⟩,(R (R Z4748 u14 14) u76 76)⟩,⟨⟨Z1235,(R Z5274 u22 22),Z1235,Z1235⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5832 u109 109) u117 117),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3713,Z6880,Z3713,Z3713⟩,(R (R Z4855 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4972 u14 14) u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u100 Z1799 100),(R (R Z5511 u29 29) u32 32),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6158 u111 111),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨(R (R Z4051 u14 14) u84 84),(R (R Z7238 u28 28) u75 75),(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨Z548,(R (R Z5067 u22 22) u84 84),Z548,Z548⟩,⟨(R u7 Z1995 7),(R (R Z5617 u32 32) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3117 116),Z6434,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨Z4561,(R Z7727 u111 111),Z4561,Z4561⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5176 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2243,(R (R Z5764 u109 109) u117 117),Z2243,Z2243⟩,⟨Z3506,(R Z6664 u111 111),Z3506,Z3506⟩,(R (R (R Z4770 u22 22) u29 29) u76 76)⟩,⟨⟨(R Z1364 u28 28),(R (R Z5299 u22 22) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2542 121),(R Z5863 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3758,(R Z6926 u77 77),Z3758,Z3758⟩,(R Z4873 u76 76)⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5006 u14 14),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5542 u29 29),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u57 Z2941 57),(R Z6212 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4153 u84 84),Z7494,(R Z4153 u84 84),(R Z4153 u84 84)⟩⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z5108 u29 29) u84 84),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5635 u32 32),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z3322,(R Z6500 u95 95),Z3322,Z3322⟩,⟨(R Z4631 u109 109),(R (R Z7767 u28 28) u111 111),(R Z4631 u109 109),(R Z4631 u109 109)⟩⟩,⟨⟨Z1112,(R Z5215 u22 22),Z1112,Z1112⟩,⟨(R u100 Z2276 100),(R Z5784 u117 117),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3569,Z6734,Z3569,Z3569⟩,(R Z4807 u76 76)⟩,⟨⟨(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R Z5435 u32 32) u109 109),(R (R (R Z1496 u77 77) u94 94) u95 95),(R (R (R Z1496 u77 77) u94 94) u95 95)⟩,⟨(R Z2637 u52 52),Z5986,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3801,(R Z7040 u75 75),Z3801,Z3801⟩,(R (R Z4894 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4922 u14 14) u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6036 u75 75),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3861,Z7102,Z3861,Z3861⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5030 u14 14) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5566 u29 29),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6358,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4339 u109 109),(R Z7558 u111 111),(R Z4339 u109 109),(R Z4339 u109 109)⟩⟩,⟨⟨(R u26 Z879 26),(R Z5143 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5725 u109 109),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3380,(R (R Z6558 u28 28) u111 111),Z3380,Z3380⟩,(R (R (R Z4733 u14 14) u76 76) u84 84)⟩,⟨⟨Z1182,(R (R Z5241 u22 22) u32 32),Z1182,Z1182⟩,⟨(R Z2396 u109 109),Z5814,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3651,Z6823,Z3651,Z3651⟩,(R (R Z4831 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4958 u14 14) u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1755,(R Z5490 u117 117),Z1755,Z1755⟩,⟨Z2826,Z6100,Z2826,Z2826⟩,⟨(R (R Z3995 u29 29) u76 76),Z7169,(R (R Z3995 u29 29) u76 76),(R (R Z3995 u29 29) u76 76)⟩⟩,⟨⟨Z484,(R Z5049 u14 14),Z484,Z484⟩,⟨Z1972,(R Z5603 u32 32),Z1972,Z1972⟩,⟨(R u121 Z3047 121),Z6406,(R u121 Z3047 121),(R u121 Z3047 121)⟩,⟨(R (R Z4455 u32 32) u117 117),Z7608,(R (R Z4455 u32 32) u117 117),(R (R Z4455 u32 32) u117 117)⟩⟩,⟨⟨Z941,(R (R Z5161 u84 84) u117 117),Z941,Z941⟩,⟨Z2198,(R Z5748 u117 117),Z2198,Z2198⟩,⟨Z3437,Z6614,Z3437,Z3437⟩,(R (R (R Z4755 u32 32) u76 76) u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z5279 u22 22),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2507,(R Z5839 u117 117),Z2507,Z2507⟩,⟨Z3722,Z6887,Z3722,Z3722⟩,(R (R Z4860 u76 76) u109 109)⟩⟩,⟨⟨⟨Z158,(R (R Z4976 u14 14) u29 29),Z158,Z158⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5515 u29 29) u32 32),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2888,(R Z6180 u75 75),Z2888,Z2888⟩,⟨(R Z4097 u14 14),(R (R Z7253 u28 28) u75 75),(R Z4097 u14 14),(R Z4097 u14 14)⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z5088 u29 29) u84 84),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨Z2033,(R (R Z5621 u32 32) u117 117),Z2033,Z2033⟩,⟨(R u126 Z3198 126),Z6448,(R u126 Z3198 126),(R u126 Z3198 126)⟩,⟨(R Z4573 u117 117),(R (R Z7740 u28 28) u95 95),(R Z4573 u117 117),(R Z4573 u117 117)⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5181 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2249,Z5769,Z2249,Z2249⟩,⟨Z3517,Z6686,Z3517,Z3517⟩,(R (R Z4775 u22 22) u76 76)⟩,⟨⟨(R Z1389 u95 95),(R (R Z5308 u22 22) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3762,(R Z6961 u28 28),Z3762,Z3762⟩,(R (R Z4878 u76 76) u109 109)⟩⟩,⟨⟨⟨Z293,(R Z5012 u14 14),Z293,Z293⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5547 u29 29) u117 117),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6224 u75 75) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4197 u22 22) u29 29),Z7506,(R (R Z4197 u22 22) u29 29),(R (R Z4197 u22 22) u29 29)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5112 u29 29) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u57 Z2091 57),(R Z5641 u32 32),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3328,Z6510,Z3328,Z3328⟩,⟨Z4649,Z7822,Z4649,Z4649⟩⟩,⟨⟨Z1121,(R Z5220 u22 22),Z1121,Z1121⟩,⟨(R u100 Z2285 100),(R (R Z5792 u109 109) u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3575,Z6743,Z3575,Z3575⟩,(R Z4811 u76 76)⟩,⟨⟨(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R Z5439 u32 32) u117 117),(R (R (R Z1574 u15 15) u29 29) u32 32),(R (R (R Z1574 u15 15) u29 29) u32 32)⟩,⟨(R u116 Z2643 116),(R Z5994 u95 95),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3808,(R Z7047 u75 75),Z3808,Z3808⟩,(R (R Z4899 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4927 u14 14) u22 22),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1731,(R Z5473 u109 109),Z1731,Z1731⟩,⟨Z2738,Z6056,Z2738,Z2738⟩,⟨Z3868,Z7124,Z3868,Z3868⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5034 u14 14) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1952,(R Z5570 u29 29),Z1952,Z1952⟩,⟨Z3018,Z6370,Z3018,Z3018⟩,⟨(R (R Z4391 u29 29) u109 109),(R Z7578 u28 28),(R (R Z4391 u29 29) u109 109),(R (R Z4391 u29 29) u109 109)⟩⟩,⟨⟨Z909,(R Z5148 u84 84),Z909,Z909⟩,⟨Z2175,(R Z5730 u109 109),Z2175,Z2175⟩,⟨Z3386,(R Z6570 u95 95),Z3386,Z3386⟩,(R (R (R Z4738 u14 14) u32 32) u76 76)⟩,⟨⟨(R Z1205 u22 22),(R (R Z5245 u22 22) u32 32),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 Z2409 63),(R Z5820 u109 109),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3689,(R Z6841 u28 28),Z3689,Z3689⟩,(R (R Z4835 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4962 u14 14) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1763,Z5496,Z1763,Z1763⟩,⟨(R u63 Z2833 63),Z6114,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨(R Z4013 u76 76),(R (R Z7205 u28 28) u75 75),(R Z4013 u76 76),(R Z4013 u76 76)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5058 u22 22) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1976,(R Z5608 u32 32),Z1976,Z1976⟩,⟨(R u121 Z3060 121),(R Z6414 u95 95),(R u121 Z3060 121),(R u121 Z3060 121)⟩,⟨Z4527,Z7637,Z4527,Z4527⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5166 u84 84) u109 109),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2212,Z5755,Z2212,Z2212⟩,⟨Z3445,Z6634,Z3445,Z3445⟩,(R (R (R Z4760 u76 76) u84 84) u109 109)⟩,⟨⟨(R u121 Z1280 121),(R (R Z5285 u22 22) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2516 57),Z5844,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3733,(R Z6891 u28 28),Z3733,Z3733⟩,(R (R Z4864 u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z4983 u14 14) u32 32) u109 109),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u100 Z1851 100),(R (R Z5519 u29 29) u32 32),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2910 116),(R Z6192 u75 75),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨(R Z4115 u14 14),(R Z7283 u75 75),(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u15 15) u29 29),(R Z5095 u84 84),(R (R (R Z623 u14 14) u15 15) u29 29),(R (R (R Z623 u14 14) u15 15) u29 29)⟩,⟨Z2050,(R (R Z5626 u32 32) u109 109),Z2050,Z2050⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6460 u95 95),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨(R Z4591 u109 109),(R Z7750 u28 28),(R Z4591 u109 109),(R Z4591 u109 109)⟩⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R Z5188 u84 84) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2258,Z5774,Z2258,Z2258⟩,⟨Z3545,Z6698,Z3545,Z3545⟩,(R (R Z4782 u22 22) u76 76)⟩,⟨⟨(R (R Z1393 u75 75) u95 95),(R (R Z5423 u29 29) u109 109),(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5962 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z6987,Z3778,Z3778⟩,(R Z4883 u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5016 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1885,(R Z5552 u29 29),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6248 u77 77),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4213 u22 22),Z7515,(R Z4213 u22 22),(R Z4213 u22 22)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5118 u32 32) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2099 57),(R (R Z5647 u32 32) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3341,(R Z6522 u111 111),Z3341,Z3341⟩,⟨(R Z4657 u117 117),(R Z7850 u111 111),(R Z4657 u117 117),(R Z4657 u117 117)⟩⟩,⟨⟨(R Z1127 u94 94),(R (R Z5226 u22 22) u29 29),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2313,Z5797,Z2313,Z2313⟩,⟨Z3611,(R Z6751 u75 75),Z3611,Z3611⟩,(R (R Z4817 u29 29) u76 76)⟩,⟨⟨(R u1 Z1663 1),Z5455,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z6004,Z2651,Z2651⟩,⟨Z3828,(R Z7055 u77 77),Z3828,Z3828⟩,(R (R (R Z4907 u14 14) u29 29) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25430 ok25430)
