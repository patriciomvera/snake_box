import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s29983 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 105560230330408) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 8855446067257749012544) (lf 1679437) (lf 1679437)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 614411) (lf 105557411708939) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8412634126500250615852) (lf 3288719399) (lf 3288719399)) (node (lf 1531272257522516036) (lf 1103472078054785036) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1121531563521802424) (lf 855765297221861396) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10134659219) (lf 85765396955164) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1035944469373550644) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 1103500667370799146) (lf 16711950553) (lf 16711950553)) (node (lf 3195173) (lf 101166210138144) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 918820093004709916) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 105560230330426) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 999873890375434248) (lf 6913024035) (lf 6913024035)) (node (lf 3375461) (lf 7969786166841337839658) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335431) (lf 123151745089547) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 119853881704488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 765688905285763084) (lf 16175194349) (lf 16175194349))) (node (node (lf 112711552835717) (lf 9329000506) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 1116987273641803820) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834291348) (lf 1103490770289606676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 7305766418486741418004) (lf 3227907) (lf 3227907))) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 136902151184567) (lf 1117012562409111604) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867162) (lf 5460866824533992112136) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211569) (lf 972886377069330464) (lf 3211569) (lf 3211569))) (node (node (lf 120956816359564) (lf 8412724189696705167388) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289221) (lf 116555346772026) (lf 117111747289221) (lf 117111747289221)) (node (lf 125909316706469) (lf 8191102041038283653128) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162479) (lf 891820490707484740) (lf 3162479) (lf 3162479)))) (node (node (node (lf 4630618117) (lf 100059182432267) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732491784) (lf 1026915279751774252) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1071978770998051014) (lf 9150621006130030886998) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023603) (lf 7969759128750899150860) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 1008922873824018516) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 116553870164020) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415303) (lf 1103475377529241626) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 14429905047) (lf 819740897981153308) (lf 14429905047) (lf 14429905047)) (node (lf 434205) (lf 864791188308705334) (lf 434205) (lf 434205)) (node (lf 53332690034775) (lf 7231790284410349322248) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 1071957877390688292) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 1035922479140667432) (lf 14966579351) (lf 14966579351)) (node (lf 127008023109831) (lf 1035951066443415610) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 1071957875511640072) (lf 16577847527) (lf 16577847527)) (node (lf 3424633) (lf 8191246189211708604484) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 125353654517812) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1035922479140782124) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 1103464381204840456) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 8781541968785162420236) (lf 16712130791) (lf 16712130791))) (node (node (lf 139277) (lf 1026943867054456843) (lf 139277) (lf 139277)) (node (lf 3691405347) (lf 105560230330420) (lf 3691405347) (lf 3691405347)) (node (lf 6510288983) (lf 1103473179177041956) (lf 6510288983) (lf 6510288983)) (node (lf 3211543) (lf 747682203089240090) (lf 3211543) (lf 3211543))) (node (node (lf 118757323341960) (lf 7527136358968959959068) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953567416) (lf 8043744286519220420662) (lf 12953567416) (lf 12953567416)) (node (lf 8265145767599913156766) (lf 8191029983444245594120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3359063) (lf 909828290939273254) (lf 3359063) (lf 3359063))) (node (node (lf 11476967587) (lf 963870381587218472) (lf 11476967587) (lf 11476967587)) (node (lf 1477229060987322376) (lf 8486421113790339317824) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16108011748) (lf 5682263784414951669772) (lf 16108011748) (lf 16108011748)) (lf 131950455947275)))) (node (node (node (node (lf 286731) (lf 3489988619) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 1080976068271767592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495237412451287052) (lf 8043744298613848326220) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13503521126143666798638) (lf 7453160222693544607756) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1663115) (lf 116557561364538) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1103490769752735756) (lf 119311307530437) (lf 119311307530437)) (node (lf 16376496348) (lf 972858889278324756) (lf 16376496348) (lf 16376496348))) (node (node (lf 10403111059) (lf 918820090991149084) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 981902372551442484) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 134703329247300) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 1071950177184858144) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704818755) (lf 963882476215304250) (lf 5704818755) (lf 5704818755)) (node (lf 15369789603) (lf 7010501413119470108680) (lf 15369789603) (lf 15369789603)) (node (lf 3506533) (lf 7969903260431649685546) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 136347495235595) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 1080987063388209192) (lf 127005875364007) (lf 127005875364007)) (node (lf 909391) (lf 9150566961834990714964) (lf 909391) (lf 909391)) (node (lf 974947) (lf 891789696731185164) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 136348770959418) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 918834384642424884) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 134700240994326) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 7969885233938512265236) (lf 3326211) (lf 3326211))) (node (node (lf 14295408773) (lf 85765799706652) (lf 14295408773) (lf 14295408773)) (node (lf 4228341787) (lf 1080987063388209204) (lf 4228341787) (lf 4228341787)) (node (lf 15101305051) (lf 6124949611188743929864) (lf 15101305051) (lf 15101305051)) (node (lf 3473717) (lf 7305658340891777351716) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 1008923970718318650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 130307497435301) (lf 828759097586614280) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342703) (lf 972886383511928902) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 105557411659787) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1116987273641361452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 794701) (lf 8855446081551400173658) (lf 794701) (lf 794701)) (node (lf 1108019663920054450) (lf 7969786150348663422988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695883) (lf 1080980467862077524) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 125351036928052) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804653068487) (lf 1103500666297057306) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326221) (lf 7969786155846221561878) (lf 3326221) (lf 3326221))) (node (node (lf 7896026205551422750854) (lf 9150404801462079504412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691372703) (lf 1026920777309962294) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393488019486) (lf 8191020976244990836744) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3391821) (lf 7453376408669798318116) (lf 3391821) (lf 3391821))) (node (node (lf 53330676293661) (lf 100059182432296) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035945575865442438) (lf 1035953265466703930) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927)) (node (lf 3539321) (lf 8191327255104513048646) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 9060565044) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 7822284272944942678060) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1103473177297993736) (lf 14698586323) (lf 14698586323)) (node (lf 2023639) (lf 6125012668180596998164) (lf 2023639) (lf 2023639))) (node (node (lf 3288604689) (lf 1117015861950873696) (lf 3288604689) (lf 3288604689)) (node (lf 100067571941522) (lf 963882476215304244) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769429) (lf 1103500666968145956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 882790193923620890) (lf 3326231) (lf 3326231))) (node (node (lf 118759605043336) (lf 8265006121918684200988) (lf 118759605043336) (lf 118759605043336)) (node (lf 5033730115) (lf 8265123229802647207990) (lf 5033730115) (lf 5033730115)) (node (lf 6510288929) (lf 828747002958528520) (lf 6510288929) (lf 6510288929)) (node (lf 3359067) (lf 7305766428382346068006) (lf 3359067) (lf 3359067))) (node (node (lf 12013854883) (lf 112155286781992) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8412670166292385923136) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 6272559594774731063308) (lf 61030076604459) (lf 61030076604459)) (lf 85765396856839)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328607272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56627600613411) (lf 1008922871206674472) (lf 56627600613411) (lf 56627600613411)) (node (lf 121509793800333) (lf 981896876067078220) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 828747003226963980) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 8265105209906579554348) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237829) (lf 1103466581033435156) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040845503) (lf 7305658332095684329492) (lf 16040845503) (lf 16040845503))) (node (node (lf 14161240211) (lf 1116978477548240924) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 117654858416180) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287405265141786) (lf 1103512763341062206) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3457321) (lf 108863999754272) (lf 3457321) (lf 3457321))) (node (node (lf 1946329101) (lf 8855392004271011168284) (lf 1946329101) (lf 1946329101)) (node (lf 6778626117) (lf 1035940071326974010) (lf 6778626117) (lf 6778626117)) (node (lf 1876069) (lf 8191093033839028895752) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 972878686393663536) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 94561892663307) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981531652230) (lf 819749693805723692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7305649320498383061004) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 1008918476045942860) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 1008906378532012084) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215151174) (lf 134702523662358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 7305604289999667413014) (lf 3547567) (lf 3547567))) (node (node (lf 10256777031044682629126) (lf 963856087936040988) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 532539) (lf 1080989262411497524) (lf 532539) (lf 532539)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 828759099465662500) (lf 3391803) (lf 3391803))) (node (node (lf 6375596059) (lf 819749693805658152) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 1080981565829988410) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029808136231) (lf 8191147077034557440008) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 999917876880851032) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 116553870114827) (lf 10000375941) (lf 10000375941)) (node (lf 783720904639398026) (lf 9150404810258172526636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 794641) (lf 8855473103149164445786) (lf 794641) (lf 794641)) (node (lf 2023543) (lf 909828289194442764) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 1035945571099918422) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 136347495383092) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798002144061571222) (lf 134701985955872) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260687) (lf 7305766419586253045782) (lf 3260687) (lf 3260687))) (node (node (lf 12416376969) (lf 963856087936090140) (lf 12416376969) (lf 12416376969)) (node (lf 12819292335) (lf 8043699250522946633782) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 6051207670890045292552) (lf 15101321423) (lf 15101321423)) (node (lf 3260753) (lf 828755801064947750) (lf 3260753) (lf 3260753))) (node (node (lf 10625756967207516209168) (lf 116553870114856) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 4765294601) (lf 1117019159478976570) (lf 4765294601) (lf 4765294601)) (node (lf 131407143297191) (lf 8781532959386884407304) (lf 131407143297191) (lf 131407143297191)) (lf 3383707))) (node (node (node (lf 2751537157) (lf 136347495333899) (lf 2751537157) (lf 2751537157)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134467) (lf 1103489669972656136) (lf 14430134467) (lf 14430134467)) (node (lf 16577650871) (lf 7231817312605183361044) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 1080989263955099748) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1035940071326974004) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 134702523793446) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083))) (node (node (lf 85232590831888008332066826) (lf 8855301932278463594524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 9150620988537844842550) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095064) (lf 747672307484590088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490139) (lf 7453376409769309945894) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 131948912001064) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 8412679173491640680512) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630361895557480490) (lf 7231790286609372577804) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85771235573788)))) (node (node (node (node (lf 1335429) (lf 116557292929064) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 1008923970718318632) (lf 56628003266595) (lf 56628003266595)) (node (lf 1062962225558880396) (lf 9150611993433217990732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1080995317645164718) (lf 7453178237092054122508) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112710479126669) (lf 125351036928011) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 8412724198492798189612) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406084) (lf 1103475377126588436) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 15973728446) (lf 7305703368091958116372) (lf 15973728446) (lf 15973728446))) (node (node (lf 46732801122309) (lf 7084324429206577840156) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 1026940568519524404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 1103503967650562116) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309867) (lf 891820483057057824) (lf 3309867) (lf 3309867))) (node (node (lf 86321998758028) (lf 8265123215508996046876) (lf 86321998758028) (lf 86321998758028)) (node (lf 117111747289283) (lf 963886874261880890) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 7231871349203642138632) (lf 195719848296484) (lf 195719848296484)) (node (lf 3441003) (lf 8191246178216592326704) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483101701) (lf 1026915279751708683) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 954857684640104492) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 9150566962934502342742) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 6494019602851450667020) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044590002182) (lf 1080976070084001868) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 1080963973643681844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441748167) (lf 1103500666028621846) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 6493992586751244533782) (lf 3260681) (lf 3260681))) (node (node (lf 12282159251) (lf 1035913683047710748) (lf 12282159251) (lf 12282159251)) (node (lf 532533) (lf 1117019159478976564) (lf 532533) (lf 532533)) (node (lf 14832803997) (lf 6124985639985762959368) (lf 14832803997) (lf 14832803997)) (node (lf 3260743) (lf 891813892295540772) (lf 3260743) (lf 3260743))) (node (node (lf 10671579287) (lf 954857684640038952) (lf 10671579287) (lf 10671579287)) (node (lf 6912925767) (lf 1035947767908483130) (lf 6912925767) (lf 6912925767)) (node (lf 13208400242012120989734) (lf 891813890416492552) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506547) (lf 7453376422963449479230) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221666949) (lf 119856096297012) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 963864884029112364) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 9150666047623862812768) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 1026940568519524363) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 981890277923356724) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 134703462531104) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7453376400973216923670) (lf 3195157) (lf 3195157))) (node (node (lf 14563844233) (lf 1035913683047759900) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 9150503894947532996662) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070927) (lf 828744803935240200) (lf 14967070927) (lf 14967070927)) (node (lf 3391829) (lf 7969786164642314584102) (lf 3391829) (lf 3391829))) (node (node (lf 2886000675) (lf 7113965608) (lf 2886000675) (lf 2886000675)) (node (lf 729157) (lf 7896125303430559924288) (lf 729157) (lf 729157)) (node (lf 16711999717) (lf 8781541966586139164680) (lf 16711999717) (lf 16711999717)) (lf 116557292929035))) (node (node (node (lf 79174032212100) (lf 1008906381149601846) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 9150449846254446313516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8043744303020015894674) (lf 1103512759717183496) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 206716307161176) (lf 738671705165398036) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1543675923) (lf 1117019160754192486) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 963886874261880884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885015) (lf 1103512761730449446) (lf 16711885015) (lf 16711885015)) (node (lf 3277089) (lf 8191246166121964421146) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 8043699236229295472668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624729795) (lf 981890277923356730) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 882780298318970888) (lf 1859683) (lf 1859683)) (node (lf 3342687) (lf 8191327237512327004198) (lf 3342687) (lf 3342687))) (node (node (lf 55528357437477) (lf 963875879145439272) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 8412697187890150195264) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 8191020978444014092300) (lf 15906676941) (lf 15906676941)) (lf 963856087935844363))))) (node (node (node (node (node (lf 155653) (lf 94560953106443) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 954875276826345512) (lf 125905692565637) (lf 125905692565637)) (node (lf 5167996997) (lf 8855464081656258527296) (lf 5167996997) (lf 5167996997)) (node (lf 62129856929839) (lf 6493929530858903093260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155211) (lf 105562444922938) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8486421102795223040044) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522515988) (lf 1103473177566429196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007277) (lf 882786895388737556) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 819740897712603164) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 116555346772020) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570708) (lf 1103512761998884906) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3162407) (lf 891803990382395424) (lf 3162407) (lf 3162407))) (node (node (lf 18143888236565) (lf 8855355975473992138780) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 1080969471201902650) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459491) (lf 1071931485487104008) (lf 7181459491) (lf 7181459491)) (node (lf 3391845) (lf 7453376411968333201450) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 126453166161960) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 1117012562409111592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 647243) (lf 8412679184486756958292) (lf 647243) (lf 647243)) (node (lf 16175194289) (lf 101164465258508) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552966797) (lf 131948912001035) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1103492969312894996) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))) (node (node (lf 14295408787) (lf 8412490002516081475612) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 1026943867054456884) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 5534653800828964536328) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244337) (lf 999907975236206624) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 8486511165991677591580) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 1080980466318344250) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (node (lf 3260783) (lf 909834889216999492) (lf 3260783) (lf 3260783)))) (node (node (node (lf 2483200005) (lf 100064886702132) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 1035922479140732972) (lf 1400875) (lf 1400875)) (node (lf 647245) (lf 1117010363385987158) (lf 647245) (lf 647245)) (node (lf 1859795) (lf 8781415867995595816972) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1008922874092453972) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 117653516009524) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441649815) (lf 134702523695130) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 6494019608349008805910) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 7527091322972686172188) (lf 100615985488019) (lf 100615985488019)) (node (lf 368669) (lf 918834384642457654) (lf 368669) (lf 368669)) (node (lf 53332690001951) (lf 7305577260705321746440) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195211) (lf 7305766427282834440228) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 94565113888808) (lf 14966841503) (lf 14966841503)) (node (lf 963883583311200390) (lf 123152416636986) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911047) (lf 7231979435594699227144) (lf 16040911047) (lf 16040911047)) (node (lf 3449251) (lf 8781541999571487998020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 126452897726516) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 94565114003500) (lf 3020201997) (lf 3020201997)) (node (lf 5839151171) (lf 1103466580228128776) (lf 5839151171) (lf 5839151171)) (node (lf 16712130775) (lf 5682272796012252938260) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 1035951068658057312) (lf 2214731785) (lf 2214731785)) (node (lf 3691405331) (lf 1080969471201902644) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769431) (lf 134702523777060) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227927) (lf 765696601867157530) (lf 3227927) (lf 3227927))) (node (node (lf 118759605059732) (lf 7822284264148849655836) (lf 118759605059732) (lf 118759605059732)) (node (lf 12953567408) (lf 8412679167994082541622) (lf 12953567408) (lf 12953567408)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297)) (node (lf 3408215) (lf 972878685722574886) (lf 3408215) (lf 3408215))) (node (node (lf 12013838499) (lf 1008906378532012072) (lf 12013838499) (lf 12013838499)) (node (lf 1663051) (lf 8855355995265201438784) (lf 1663051) (lf 1663051)) (node (lf 16644882660) (lf 666609712812425228) (lf 16644882660) (lf 16644882660)) (lf 136348502523915)))) (node (node (node (node (lf 548875) (lf 9328558120) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 1117004865827602472) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 9150548943038434689100) (lf 121509793849541) (lf 121509793849541)) (node (lf 13503521126143398363182) (lf 6051225687487578062860) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1155085) (lf 117653516009483) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 7896161321232462676012) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 1103500665357533196) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577847519) (lf 828752501322055700) (lf 16577847519) (lf 16577847519))) (node (node (lf 12013723795) (lf 1008892084880736284) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 1008923970718318644) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275482) (lf 134703463465030) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 891809487940616224) (lf 3309863) (lf 3309863))) (node (node (lf 1946378261) (lf 8265096193911231774748) (lf 1946378261) (lf 1946378261)) (node (lf 6778560579) (lf 981896874993221690) (lf 6778560579) (lf 6778560579)) (node (lf 15504007363) (lf 7231862342004387381256) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 8781623050071129653290) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 136348770959400) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 1117015860944044072) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 909804095509102604) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 1008911878707740736) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416605737) (lf 954863182198259764) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232641372183) (lf 1103472078725873686) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 8191246162823429537812) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 864776894657495068) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959775259) (lf 1117015860944044084) (lf 3959775259) (lf 3959775259)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 7969741127546529169444) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 1116978477548781596) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 1026938369496236090) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 7231916385199915925512) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408241) (lf 999907981276201030) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000343173) (lf 105562444922932) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 819749694074175532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 925773) (lf 8486529214475047567450) (lf 925773) (lf 925773)) (node (lf 2040053) (lf 8781442889593360089100) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 1008923973335646294) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 126450682773556) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976533143) (lf 134701180551200) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162383) (lf 8781442895090918227990) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 864776894657544220) (lf 10134659209) (lf 10134659209)) (node (lf 12953575607) (lf 1080963973643714614) (lf 12953575607) (lf 12953575607)) (node (lf 123710025195735) (lf 8781316786604770230280) (lf 123710025195735) (lf 123710025195735)) (node (lf 3490125) (lf 7969885242734605287460) (lf 3490125) (lf 3490125))) (node (node (lf 10625612834976808796176) (lf 3892740136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8486466157489704943750) (lf 125351439925306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959)) (lf 3187075))) (node (node (node (lf 1368199) (lf 7113965579) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 7896071249239915102252) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103475376321282056) (lf 14295916739) (lf 14295916739)) (node (lf 2023607) (lf 6272586620770541846548) (lf 2023607) (lf 2023607))) (node (node (lf 270353) (lf 1117015860944044043) (lf 270353) (lf 270353)) (node (lf 3557187621) (lf 981896874993221684) (lf 3557187621) (lf 3557187621)) (node (lf 8120901717) (lf 1103503965503078436) (lf 8120901717) (lf 8120901717)) (node (lf 3162395) (lf 891797393312579610) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 8412580074508629049372) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401457315872) (lf 7231817306008113594376) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835))) (node (node (lf 15235080355) (lf 117653516009512) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 8855392024062220468288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545429098570) (lf 6493920523659648335884) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85765396856843)))) (node (node (node (node (lf 1106053) (lf 105562176487464) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 1026937269984591912) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886822541) (lf 8486511192379956658252) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194287) (lf 7010456379322219577356) (lf 16175194287) (lf 16175194287))) (node (node (lf 86321394720901) (lf 123151745236999) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702699) (lf 8265123224305089069100) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 134700106776596) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510730462) (lf 6494019607249497178132) (lf 16510730462) (lf 16510730462))) (node (node (lf 7748434236364146507923) (lf 774704901304713244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1080981565829988404) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610379350227) (lf 1103490773510832196) (lf 122610379350227) (lf 122610379350227)) (node (lf 3162411) (lf 118759604551712) (lf 3162411) (lf 3162411))) (node (node (lf 86322065875085) (lf 8043744272225569259548) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778691653) (lf 112157300195386) (lf 6778691653) (lf 6778691653)) (node (lf 195719848542276) (lf 6494001586253917896712) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539303) (lf 7305766433879904206896) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1089541) (lf 94567328596012) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 94561892728876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 8265123247394833252438) (lf 7449862223) (lf 7449862223)) (node (lf 1666396739890462770) (lf 7969732107153134878732) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385055) (lf 1026932871938015243) (lf 385055) (lf 385055)) (node (lf 62125695672337) (lf 1026920777309929524) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038939215151126) (lf 1103486372377247766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178761) (lf 7969687076654419230742) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044239291965446) (lf 981870486713958428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 483381) (lf 1117018059967332404) (lf 483381) (lf 483381)) (node (lf 15101305037) (lf 5534689829625983565832) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 94561892663336) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 1117010363385823290) (lf 1630279) (lf 1630279)) (node (lf 65427854647335) (lf 8781442887394336833544) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359091) (lf 1071975470918910040) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074117765) (lf 116557561364532) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742090) (lf 864785690750566444) (lf 95669055742090) (lf 95669055742090)) (node (lf 925713) (lf 9150612004428334268512) (lf 925713) (lf 925713)) (node (lf 8121147495) (lf 972878683977744396) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 1080981567373705302) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 918839882200645684) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076770979996205891734) (lf 16443179040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293455) (lf 7305793441184017317910) (lf 3293455) (lf 3293455))) (node (node (lf 14563860617) (lf 981870486714007580) (lf 14563860617) (lf 14563860617)) (node (lf 12819292319) (lf 8265060179407863906358) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 6124994647185017716744) (lf 15101321375) (lf 15101321375)) (node (lf 3293521) (lf 7305676356389798494246) (lf 3293521) (lf 3293521))) (node (node (lf 1335331) (lf 117653515960360) (lf 1335331) (lf 1335331)) (node (lf 729159) (lf 136347495776314) (lf 729159) (lf 729159)) (node (lf 135805189808295) (lf 7453376393276635529224) (lf 135805189808295) (lf 135805189808295)) (lf 9060024331))) (node (node (node (lf 2751602697) (lf 136348770959412) (lf 2751602697) (lf 2751602697)) (node (lf 792728653582860428) (lf 8486367059599694495788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 1103490769484300296) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 7305604288900155785236) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 126452897759334) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 112157300195380) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384981) (lf 1103489671985922086) (lf 14564384981) (lf 14564384981)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 9150449837458353291292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 918839882200645690) (lf 13624713411) (lf 13624713411)) (node (lf 15101313244) (lf 792708304429383688) (lf 15101313244) (lf 15101313244)) (node (lf 3162463) (lf 7969885243834116915238) (lf 3162463) (lf 3162463))) (node (node (lf 1351717) (lf 136347495383080) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 8855401031261475225664) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957)) (lf 918820095219302428)))) (node (node (node (node (lf 1597573) (lf 117656804573224) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 1117010363385823272) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062970472097464460) (lf 8855473095452583051340) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 7969687071156861091852) (lf 1974385) (lf 1974385))) (node (node (lf 112711552868493) (lf 125353654517818) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 8855446056262632734764) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834406036) (lf 134702523645972) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 8781442893991406600212) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931262867980292) (lf 7527046286976412385308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651826838) (lf 1035947767908483124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066907) (lf 1103512763743715396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326251) (lf 972885277557686304) (lf 3326251) (lf 3326251))) (node (node (lf 120956816408724) (lf 8486484144393913319452) (lf 120956816408724) (lf 120956816408724)) (node (lf 125907840311491) (lf 981901273039798330) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789637) (lf 7305658325498614562824) (lf 15369789637) (lf 15369789637)) (node (lf 3457387) (lf 8781541988576371720240) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630585349) (lf 94565113888779) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 963864884029063212) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8412724221582542372950) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 828755799320117260) (lf 2007219) (lf 2007219))) (node (node (lf 1187979) (lf 1117004867103031372) (lf 1187979) (lf 1187979)) (node (lf 91882494582086001678942224) (lf 1116992771199516724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881991) (lf 134700509429786) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293449) (lf 828752501456273430) (lf 3293449) (lf 3293449))) (node (node (lf 14429642899) (lf 85769020932124) (lf 14429642899) (lf 14429642899)) (node (lf 532525) (lf 131948912394292) (lf 532525) (lf 532525)) (node (lf 14832738461) (lf 6493920521460625080328) (lf 14832738461) (lf 14832738461)) (node (lf 3342663) (lf 909828290805055524) (lf 3342663) (lf 3342663))) (node (node (lf 12819095707) (lf 963864884028997672) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 1080983764853276730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911075) (lf 909828288926007304) (lf 16040911075) (lf 16040911075)) (node (lf 3252619) (lf 7969885257028256448574) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 123154362794036) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 1080989262411546724) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 7969876222341210996748) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1035947770123173978) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 1008911876090232884) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 134704670638112) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 7969885235038023893014) (lf 3227925) (lf 3227925))) (node (node (lf 14564139157) (lf 85769020981276) (lf 14564139157) (lf 14564139157)) (node (lf 106115691389105) (lf 8043735279319965663286) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 7231799291609604079624) (lf 14967070879) (lf 14967070879)) (node (lf 3424597) (lf 855785095410728998) (lf 3424597) (lf 3424597))) (node (node (lf 3422871587) (lf 131948911951912) (lf 3422871587) (lf 3422871587)) (node (lf 565257) (lf 8043699256020504772672) (lf 565257) (lf 565257)) (node (lf 16712081639) (lf 8191327221019652587528) (lf 16712081639) (lf 16712081639)) (lf 119855827861515))) (node (node (node (lf 106507) (lf 1026920779659116598) (lf 106507) (lf 106507)) (node (lf 1062946280693858444) (lf 7822338316140471222316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 1103463281961631756) (lf 1744981) (lf 1744981)) (node (lf 25233924184) (lf 747678904554356756) (lf 25233924184) (lf 25233924184))) (node (node (lf 1812111379) (lf 131950455947370) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 981901273039798324) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 134702523826218) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293473) (lf 7969903251635556663322) (lf 3293473) (lf 3293473))) (node (node (lf 981871590655615114) (lf 8265060165114212745244) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14161600707) (lf 1008911876090232890) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 891787497707929608) (lf 6913040483) (lf 6913040483)) (node (lf 3440993) (lf 828759099868315690) (lf 3440993) (lf 3440993))) (node (node (lf 55528894308389) (lf 981890277923356712) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 8855419045659984740416) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676909) (lf 8781316788803793485836) (lf 15906676909) (lf 15906676909)) (lf 1008892087498440732))))) (node (node (node (node (node (lf 286725) (lf 94567328481320) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 1008918473160097832) (lf 94569074278532) (lf 94569074278532)) (node (lf 5167996941) (lf 8043735291414593568844) (lf 5167996941) (lf 5167996941)) (node (lf 13503521126143666995278) (lf 7231799293808627335180) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1269899) (lf 112159514787898) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 918828889097732140) (lf 7449485359) (lf 7449485359)) (node (lf 12544182333624451366932) (lf 134702523580428) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 891794094777696276) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 85765799608348) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 1080980466318344244) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 1103489672657010736) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 792726996127137824) (lf 3211559) (lf 3211559))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 1116998268757737530) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 6125057697579801018376) (lf 15504023779) (lf 15504023779)) (node (lf 3424613) (lf 7969885246033140170794) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 9329000488) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1026943867054456872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 647239) (lf 9150548947436481200212) (lf 647239) (lf 647239)) (node (lf 16175177905) (lf 855760899175350284) (lf 16175177905) (lf 16175177905))) (node (node (lf 6346382602072256233604) (lf 131950724382778) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 100059450884148) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 1103500665894404116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3285391) (lf 7969876226739257507860) (lf 3285391) (lf 3285391))) (node (node (lf 10537312389) (lf 9150359765465805717532) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 1035951066443415604) (lf 16711688377) (lf 16711688377)) (node (lf 990912328639266970) (lf 5682227753418909384712) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309873) (lf 1071965570347876384) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 8855446047466539712540) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 1117009263874179130) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 7231889363602151653384) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 972885284000301124) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 3892740107) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 94565113954348) (lf 58827831877675) (lf 58827831877675)) (node (lf 794703) (lf 8486511200076538052698) (lf 794703) (lf 794703)) (node (lf 1859763) (lf 828759097855049740) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 1026937272333533268) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 119852807700532) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976631495) (lf 1103486372645683226) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260685) (lf 8781415873493153955862) (lf 3260685) (lf 3260685))) (node (node (lf 118209782145171) (lf 8264961085922410414108) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 954863182198292534) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 7453151213295266594824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244363) (lf 7305793448880598712356) (lf 3244363) (lf 3244363))) (node (node (lf 999903581552459926) (lf 1080958476085461032) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035941177349128326) (lf 1080987063388209210) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911015) (lf 7305766411889671651336) (lf 16040911015) (lf 16040911015)) (node (lf 3473785) (lf 8191264204709729747014) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 126450682724363) (lf 581639) (lf 581639)) (node (lf 11068262641749675245580) (lf 1080958476085575724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151123) (lf 134699301470216) (lf 5839151123) (lf 5839151123)) (node (lf 16712130743) (lf 7305586274501646270484) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473609) (lf 123154362876000) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1116998268757737524) (lf 12282388643) (lf 12282388643)) (node (lf 8120901719) (lf 1103489671851704356) (lf 8120901719) (lf 8120901719)) (node (lf 3277079) (lf 101165404782618) (lf 3277079) (lf 3277079))) (node (node (lf 972878684649324680) (lf 7896071240443822080028) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953518256) (lf 8486466144289054965814) (lf 12953518256) (lf 12953518256)) (node (lf 6510338137) (lf 693629111553441800) (lf 6510338137) (lf 6510338137)) (node (lf 3424599) (lf 999900283486847014) (lf 3424599) (lf 3424599))) (node (node (lf 15235063971) (lf 1026920777309929512) (lf 15235063971) (lf 15235063971)) (node (lf 58829979623499) (lf 7896161332227578953792) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964582) (lf 6051198665889813790732) (lf 16644964582) (lf 16644964582)) (lf 85770966990876)))) (node (node (node (node (lf 286739) (lf 100064618266664) (lf 286739) (lf 286739)) (node (lf 125355869642884) (lf 963886874261880872) (lf 125355869642884) (lf 125355869642884)) (node (lf 130305886871749) (lf 8265123241897275113548) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503516619794991923246) (lf 6125012663782550487052) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 80999653353768227677749252) (lf 117657073008698) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8265096202707324796972) (lf 4228243495) (lf 4228243495)) (node (lf 121510330785989) (lf 1103512759985618956) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577847487) (lf 7305649324896429572116) (lf 16577847487) (lf 16577847487))) (node (node (lf 14161207443) (lf 1026906483658653724) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 1026938369496236084) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 134704671424600) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 1071953475719790624) (lf 3326247) (lf 3326247))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 1008918473160097850) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007331) (lf 7305649318299359805448) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 882806693846089776) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 94561490010123) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1117018059967332392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 972854491231813644) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 981896878281670732) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055115281) (lf 963870381587218484) (lf 26941055115281) (lf 26941055115281)) (node (lf 65427317907479) (lf 1103473178237517846) (lf 65427317907479) (lf 65427317907479)) (node (lf 3482023) (lf 8781541973183208931348) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 918820090991247388) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1035953265466703924) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 828755800930730020) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 9150666010240467468316) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 1035945568885194810) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 7305703361494888349704) (lf 1892455) (lf 1892455)) (node (lf 3441009) (lf 1071965575314260038) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074084997) (lf 112155286732811) (lf 11074084997) (lf 11074084997)) (node (lf 96218878664867) (lf 7527091331768779194412) (lf 96218878664867) (lf 96218878664867)) (node (lf 7584096333) (lf 8855464095949909688410) (lf 7584096333) (lf 7584096333)) (node (lf 2007269) (lf 882806691430170636) (lf 2007269) (lf 2007269))) (node (node (lf 1433735) (lf 1008923973604081750) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 7114014772) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 134701314785312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211535) (lf 882806692101259286) (lf 3211535) (lf 3211535))) (node (node (lf 12416376981) (lf 918820090991296540) (lf 12416376981) (lf 12416376981)) (node (lf 12953575599) (lf 1116992771199549494) (lf 12953575599) (lf 12953575599)) (node (lf 15101321435) (lf 5682272789415183171592) (lf 15101321435) (lf 15101321435)) (node (lf 3178833) (lf 8191246171619522560036) (lf 3178833) (lf 3178833))) (node (node (lf 10625756950164884652048) (lf 105557411659816) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 581701) (lf 1080989262411497530) (lf 581701) (lf 581701)) (node (lf 131407143526599) (lf 7969876220142187741192) (lf 131407143526599) (lf 131407143526599)) (lf 3219847))) (node (node (node (lf 1630343) (lf 9329000500) (lf 1630343) (lf 1630343)) (node (lf 130303739125925) (lf 8043645201829859950636) (lf 130303739125925) (lf 130303739125925)) (node (lf 14295916691) (lf 134702523547656) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 828747003763834900) (lf 16577781975) (lf 16577781975))) (node (node (lf 401425) (lf 1117015862219309152) (lf 401425) (lf 401425)) (node (lf 3557072917) (lf 1008918473160097844) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 1103512761596231716) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 909811792090497050) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 8486367050803601473564) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570617411) (lf 8855446061760190873654) (lf 5570617411) (lf 5570617411)) (node (lf 123710025212121) (lf 7305604282303086018568) (lf 123710025212121) (lf 123710025212121)) (node (lf 3440987) (lf 7453367402570055188518) (lf 3440987) (lf 3440987))) (node (node (lf 12013887651) (lf 123151745237032) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8043744292016778559552) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1630363545429098538) (lf 828743704692031500) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771235524636)))) (node (node (node (node (lf 1138821) (lf 112159246352424) (lf 1138821) (lf 1138821)) (node (lf 56628003282983) (lf 1117009263874179112) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472097464516) (lf 9150593979034708475980) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040911055) (lf 7231817308207136849932) (lf 16040911055) (lf 16040911055))) (node (node (lf 95117487743109) (lf 123151745237003) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702695) (lf 981879283881033772) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 1103472078591655956) (lf 119311307415701) (lf 119311307415701)) (node (lf 16510730430) (lf 7305676346494193844244) (lf 16510730430) (lf 16510730430))) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1117010363385823284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350219) (lf 1103492972534120516) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195179) (lf 882809985133166624) (lf 3195179) (lf 3195179))) (node (node (lf 121506572230797) (lf 8265105201110486532124) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704818693) (lf 1080976068271767610) (lf 5704818693) (lf 5704818693)) (node (lf 195719848542244) (lf 828753600028393480) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 7305793455477668479024) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 864785690750517292) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 8486484176279750525014) (lf 13893198023) (lf 13893198023)) (node (lf 2023669) (lf 828753600296828940) (lf 2023669) (lf 2023669))) (node (node (lf 647199) (lf 112157300195339) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 1035927976698888244) (lf 62126769446953) (lf 62126769446953)) (node (lf 103367511405016791359471638) (lf 1103489670912180246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211529) (lf 891795194289324054) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 1008892084880834588) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483373) (lf 126450951569460) (lf 483373) (lf 483373)) (node (lf 15101304989) (lf 5682263782215928414216) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7969786163542802956324) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 864785690750451752) (lf 6375596055) (lf 6375596055)) (node (lf 6912794691) (lf 1008926169741606970) (lf 6912794691) (lf 6912794691)) (node (lf 13208400242012121219110) (lf 855785093397463048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391859) (lf 7305793463174249873470) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221601413) (lf 117653515960331) (lf 13221601413) (lf 13221601413)) (node (lf 94569476931722) (lf 918828887084318764) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716473472877428752) (lf 8855473106447699329120) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 8121147479) (lf 7305766414088694906892) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 1117010364661170262) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880016) (lf 954868679756480564) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798002144061472918) (lf 134702925594656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326223) (lf 7453367393773962166294) (lf 3326223) (lf 3326223))) (node (node (lf 14564139159) (lf 1008892084880883740) (lf 14564139159) (lf 14564139159)) (node (lf 864796144030826654) (lf 8486421108292781178934) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099727) (lf 6272568599774962565128) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342673) (lf 828759099599880230) (lf 3342673) (lf 3342673))) (node (node (lf 2617548835) (lf 119852807651368) (lf 2617548835) (lf 2617548835)) (node (lf 581641) (lf 1117024657037197370) (lf 581641) (lf 581641)) (node (lf 9076870067985174806694) (lf 7969885227341442498568) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 100064618266635))) (node (node (node (lf 9740061023700435124228) (lf 100059450884107) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907620) (lf 864785693569187884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1103500665089097736) (lf 14698569923) (lf 14698569923)) (node (lf 206716307161176) (lf 7453178241490100633620) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 96766755176584) (lf 1080990363466727526) (lf 96766755176584) (lf 96766755176584)) (node (lf 34638307581975) (lf 1080976068271767604) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 1103490771497566246) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211553) (lf 891813891624452122) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 7822338307344378200092) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 954868679756480570) (lf 14161584323) (lf 14161584323)) (node (lf 15101313240) (lf 101164196823048) (lf 15101313240) (lf 15101313240)) (node (lf 3277151) (lf 8191246172719034187814) (lf 3277151) (lf 3277151))) (node (node (lf 29139809902627) (lf 918839882200645672) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410282221763) (lf 9150548936441364922432) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175177933) (lf 7453151215494289850380) (lf 16175177933) (lf 16175177933)) (lf 954848891969896476)))) (node (node (node (node (lf 1138823) (lf 119852807553035) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 1008926169741606952) (lf 56628540203047) (lf 56628540203047)) (node (lf 8707854107422429315212) (lf 9150621000632472748108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210993) (lf 738667307118886924) (lf 7584210993) (lf 7584210993))) (node (node (lf 95118293049477) (lf 126450682773515) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 8855464070661142249516) (lf 12819226795) (lf 12819226795)) (node (lf 9002984002601856041108) (lf 1103486372243030036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 882806691967041556) (lf 3187075) (lf 3187075))) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 119853881704500) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245001371) (lf 1103500669249847366) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522861) (lf 999906875724562464) (lf 3522861) (lf 3522861))) (node (node (lf 120956816408716) (lf 981870487788011548) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377182403) (lf 1008922871206674490) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789605) (lf 7453232278088559411208) (lf 15369789605) (lf 15369789605)) (node (lf 3506539) (lf 8781623053369664536624) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1409392645) (lf 1080958477629521964) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 981879282806980652) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040714439) (lf 9150593984532266614870) (lf 16040714439) (lf 16040714439)) (node (lf 2023651) (lf 7305676342096147333132) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 963886877550231636) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491191824) (lf 105557411708980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653084887) (lf 1103472078994309146) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326217) (lf 7305649325995941199894) (lf 3326217) (lf 3326217))) (node (node (lf 12282224791) (lf 1080949679992504348) (lf 12282224791) (lf 12282224791)) (node (lf 532509) (lf 136347495776308) (lf 532509) (lf 532509)) (node (lf 8265136760400524181660) (lf 828743704423596040) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3457353) (lf 972878685588357156) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 981879282806915112) (lf 14966579355) (lf 14966579355)) (node (lf 127007486173379) (lf 1117012562409111610) (lf 127007486173379) (lf 127007486173379)) (node (lf 15504007367) (lf 972878683709308936) (lf 15504007367) (lf 15504007367)) (node (lf 3375481) (lf 7453376426261984362564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 123154631229492) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1008900880973905964) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933443) (lf 1103458883646619656) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 1080983766396960858) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 1026926274868150324) (lf 3557187619) (lf 3557187619)) (node (lf 5973401685) (lf 134705073340448) (lf 5973401685) (lf 5973401685)) (node (lf 3277077) (lf 8191246163922941165590) (lf 3277077) (lf 3277077))) (node (node (lf 14564139145) (lf 1080949679992553500) (lf 14564139145) (lf 14564139145)) (node (lf 106115624272048) (lf 8265096208204882935862) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038159) (lf 7305586267904576503816) (lf 14967038159) (lf 14967038159)) (node (lf 3473749) (lf 882806693175001126) (lf 3473749) (lf 3473749))) (node (node (lf 6644097059) (lf 136347495333928) (lf 6644097059) (lf 6644097059)) (node (lf 5973254153) (lf 8265060184905422045248) (lf 5973254153) (lf 5973254153)) (node (lf 16712081637) (lf 8781623031379431981064) (lf 16712081637) (lf 16712081637)) (lf 123154362793995))) (node (node (node (lf 221195) (lf 1035927978913873974) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1103464381473275916) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130777) (lf 765693303332274196) (lf 16712130777) (lf 16712130777))) (node (node (lf 3422724115) (lf 1117024658043895920) (lf 3422724115) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1008922871206674484) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 1103489672254357546) (lf 15101272277) (lf 15101272277)) (node (lf 3326241) (lf 101166075904032) (lf 3326241) (lf 3326241))) (node (node (lf 981870491076804746) (lf 8412634117704157593628) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 15235342531) (lf 1026926274868150330) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 909801896485847048) (lf 7181475939) (lf 7181475939)) (node (lf 3490145) (lf 7010555475006696325162) (lf 3490145) (lf 3490145))) (node (node (lf 55528894341157) (lf 1008911876090232872) (lf 55528894341157) (lf 55528894341157)) (node (lf 981896882577490058) (lf 8412724209487914467392) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906480301) (lf 5682272791614206427148) (lf 15906480301) (lf 15906480301)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 155659) (lf 9060122664) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 1026932871938015272) (lf 125355869642914) (lf 125355869642914)) (node (lf 5167947789) (lf 9150539935839179931724) (lf 5167947789) (lf 5167947789)) (node (lf 110620845065368920025317422) (lf 7305586270103599759372) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1400971) (lf 116553870163979) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8855355984270085161004) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522401300) (lf 1103489670241091596) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1941725) (lf 909808493555613716) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 864776894657396764) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1117009263874179124) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1103500667773452336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 891806189405683744) (lf 3227943) (lf 3227943))) (node (node (lf 2214830107) (lf 7896161312436369653788) (lf 2214830107) (lf 2214830107)) (node (lf 5167947843) (lf 954875276826345530) (lf 5167947843) (lf 5167947843)) (node (lf 15369789635) (lf 828752500516749320) (lf 15369789635) (lf 15369789635)) (node (lf 3457381) (lf 8781541985277836836906) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 131950455947304) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 123152416636968) (lf 127005875298467) (lf 127005875298467)) (node (lf 778319) (lf 8855419056655101018196) (lf 778319) (lf 778319)) (node (lf 132507124990128) (lf 882782497342226444) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7526974222789667537028) (lf 136347495383051) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 864791188308672564) (lf 1450033) (lf 1450033)) (node (lf 52232641470487) (lf 1103512760522489876) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 7453376399873705295892) (lf 3318163) (lf 3318163))) (node (node (lf 14295474325) (lf 819740897712701468) (lf 14295474325) (lf 14295474325)) (node (lf 136352328261814) (lf 123152416636980) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 630578716770140168) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797))) (node (node (lf 2214846487) (lf 9150593952646429409308) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 981902372551442490) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369543845) (lf 7305676339897124077576) (lf 15369543845) (lf 15369543845)) (node (lf 3309935) (lf 909835988728627270) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630814725) (lf 9328607284) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 1080958476085526572) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 925775) (lf 1008926170412744794) (lf 925775) (lf 925775)) (node (lf 1728691) (lf 7305703363693911605260) (lf 1728691) (lf 1728691))) (node (node (lf 1433739) (lf 1035944471588290644) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 123151745237044) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 1103490770692259866) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293453) (lf 7305703369191469744150) (lf 3293453) (lf 3293453))) (node (node (lf 118209782210711) (lf 8486322014807327686684) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244535) (lf 1008906378532044854) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 7969660047360073564168) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342667) (lf 7969876235535350530084) (lf 3342667) (lf 3342667))) (node (node (lf 35736342749213) (lf 1116987273641295912) (lf 35736342749213) (lf 35736342749213)) (node (lf 1035945575395639430) (lf 1117015860944044090) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 7969849198544423469064) (lf 16577781959) (lf 16577781959)) (node (lf 3506553) (lf 8781560015069509140550) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 126453166161972) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 1116987273641410604) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 1103472077786349576) (lf 14430150867) (lf 14430150867)) (node (lf 2023655) (lf 6051225691885624573972) (lf 2023655) (lf 2023655))) (node (node (lf 139273) (lf 1080987064931844192) (lf 139273) (lf 139273)) (node (lf 12282388627) (lf 954875276826345524) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 1103490771363348516) (lf 6510288981) (lf 6510288981)) (node (lf 3293463) (lf 855768595756744730) (lf 3293463) (lf 3293463))) (node (node (lf 118759605059720) (lf 8043645193033766928412) (lf 118759605059720) (lf 118759605059720)) (node (lf 1597507) (lf 9150548930943806783542) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 6125012661583527231496) (lf 6510338081) (lf 6510338081)) (node (lf 3490135) (lf 1071957877524906022) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 105557411708968) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 8265096213702441074752) (lf 58829979639883) (lf 58829979639883)) (node (lf 16644964580) (lf 6124985642184786214924) (lf 16644964580) (lf 16644964580)) (lf 774704907143184412)))) (node (node (node (node (lf 548883) (lf 100059182333963) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 981901273039798312) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194343) (lf 6272586616372495335436) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000833945388945089052676) (lf 119852807700491) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 117112149942421) (lf 1103464382010146836) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577716415) (lf 828753600833699860) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013756563) (lf 85769020833820) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 1035945568885194804) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 1103500668712976446) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408169) (lf 107764488110112) (lf 3408169) (lf 3408169))) (node (node (lf 2214830101) (lf 8486457122796149047324) (lf 2214830101) (lf 2214830101)) (node (lf 5704884293) (lf 1026932871938015290) (lf 5704884293) (lf 5704884293)) (node (lf 1035953273856082082) (lf 7969732104954111623176) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 891813893100847152) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 94567328546860) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 136347495776296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 9150593983432754987092) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 828752500785184780) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 1008918475777507404) (lf 253963) (lf 253963)) (node (lf 62125695672361) (lf 981884780365135924) (lf 62125695672361) (lf 62125695672361)) (node (lf 65426780905495) (lf 1103475377260806166) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 693636808134836246) (lf 3514795) (lf 3514795))) (node (node (lf 10256632915856606773254) (lf 954848888547082268) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584834533905444192282) (lf 125351439925300) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3522871) (lf 7969759141945038684196) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 94561490010152) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 117654858416186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 56631493189671) (lf 7969786148149640167432) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457393) (lf 972888582535184458) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221568645) (lf 112159514787892) (lf 13221568645) (lf 13221568645)) (node (lf 783720904639398026) (lf 8412535047308448284716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 925793) (lf 1035947768177016922) (lf 925793) (lf 925793)) (node (lf 2007253) (lf 891813890684928012) (lf 2007253) (lf 2007253))) (node (node (lf 1695879) (lf 1026938371845161046) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 131948912001076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8191327264458147414166) (lf 134701583253536) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244303) (lf 891813891356016662) (lf 3244303) (lf 3244303))) (node (node (lf 14563860629) (lf 954848888547131420) (lf 14563860629) (lf 14563860629)) (node (lf 12953575583) (lf 7896125297933001785398) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 675614713043927048) (lf 15101321431) (lf 15101321431)) (node (lf 3244369) (lf 8781541981979301953572) (lf 3244369) (lf 3244369))) (node (node (lf 10625756967207516225552) (lf 112155286732840) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973270597) (lf 1117018059967332410) (lf 5973270597) (lf 5973270597)) (node (lf 127008828350631) (lf 8191237149027105013768) (lf 127008828350631) (lf 127008828350631)) (lf 3416479))) (node (node (node (lf 1122313) (lf 131948911951883) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1103486371437723656) (lf 14698602707) (lf 14698602707)) (node (lf 16577781943) (lf 7010456383720266088468) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1035953267681312868) (lf 9731940489) (lf 9731940489)) (node (lf 1387137825643986964) (lf 1026932871938015284) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709622509781) (lf 1103475378334548006) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 972862187813208090) (lf 3244315) (lf 3244315))) (node (node (lf 85231410240267290920763402) (lf 864776897476165660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 9150593966940080570422) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095064) (lf 738665108095631368) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 7969876236634862157862) (lf 3473755) (lf 3473755))) (node (node (lf 15235113123) (lf 7114014760) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8265105220901695832128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545428901930) (lf 7010429357724455305228) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 85765799510027)))) (node (node (node (node (lf 1204357) (lf 112155286634507) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 981902372551442472) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 8855464088253328293964) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 7305604284502109274124) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 123154631229498) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 8855419034664868462636) (lf 12819243183) (lf 12819243183)) (node (lf 121510330671253) (lf 1103473178103300116) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510599358) (lf 8781415872393642328084) (lf 16510599358) (lf 16510599358))) (node (node (lf 46732801187861) (lf 774704901707366428) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 1008926169741606964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 1103500669115629636) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260715) (lf 891817184522125344) (lf 3260715) (lf 3260715))) (node (node (lf 121506572181645) (lf 9150548916650155622428) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 1117004865827602490) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603336999258325028) (lf 7010510420318724866056) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391851) (lf 7453376415266868084784) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 954857688062918700) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 918828887084269612) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 8855419057754612645974) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 7305658327697637818380) (lf 2007267) (lf 2007267))) (node (node (lf 647215) (lf 1080976069815566412) (lf 647215) (lf 647215)) (node (lf 62125695639569) (lf 100062672109620) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610110882003) (lf 1103490770423824406) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227913) (lf 6272631657866327261206) (lf 3227913) (lf 3227913))) (node (node (lf 10671546515) (lf 1026906483658752028) (lf 10671546515) (lf 10671546515)) (node (lf 483357) (lf 1080990361923141684) (lf 483357) (lf 483357)) (node (lf 14832804045) (lf 666607513789169672) (lf 14832804045) (lf 14832804045)) (node (lf 3227975) (lf 882806693040783396) (lf 3227975) (lf 3227975))) (node (node (lf 6375858207) (lf 918828887084204072) (lf 6375858207) (lf 6375858207)) (node (lf 5839118407) (lf 1026940568519524410) (lf 5839118407) (lf 5839118407)) (node (lf 13208400238163494748198) (lf 882806691161735176) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424627) (lf 7969876249829001691198) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074183301) (lf 119852807651339) (lf 11074183301) (lf 11074183301)) (node (lf 95668988559498) (lf 954857684640153644) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 9150621011627589025888) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7453340366678639755276) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 1008926172358901850) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564863632) (lf 963875879145439284) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076798001593970114710) (lf 134703328296992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178773) (lf 7969876227838769135638) (lf 3178773) (lf 3178773))) (node (node (lf 12416360585) (lf 1026906483658801180) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 8855355989767643299894) (lf 1581121) (lf 1581121)) (node (lf 14967070935) (lf 6493929528659879837704) (lf 14967070935) (lf 14967070935)) (node (lf 3375445) (lf 7305703377987562766374) (lf 3375445) (lf 3375445))) (node (node (lf 2885984291) (lf 123151745187880) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 7822338327135587500096) (lf 5973270537) (lf 5973270537)) (node (lf 16175128805) (lf 8191246156226359771144) (lf 16175128805) (lf 16175128805)) (lf 112159246352395))) (node (node (node (lf 9731907717) (lf 100064886734902) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 8855301941074556616748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1103503963624030216) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 7969687075554907602964) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 1117019160485757030) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 1117004865827602484) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 1103500667102363686) (lf 15101272279) (lf 15101272279)) (node (lf 3244321) (lf 7305793443383040573466) (lf 3244321) (lf 3244321))) (node (node (lf 711654513434574986) (lf 7896125283639350624284) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235326147) (lf 963875879145439290) (lf 15235326147) (lf 15235326147)) (node (lf 15101296856) (lf 855758700152094728) (lf 15101296856) (lf 15101296856)) (node (lf 3318163) (lf 8781541983078813581350) (lf 3318163) (lf 3318163))) (node (node (lf 29140078370853) (lf 954868679756480552) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 8265123235300205346880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 7969660049559096819724) (lf 16175177901) (lf 16175177901)) (lf 963856091224653852)))) (node (node (node (node (lf 1204359) (lf 123154362794024) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1026940568519524392) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062970472097415308) (lf 9150666036628746534988) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 202317723713584) (lf 747674506507845644) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 112710479093893) (lf 7114014731) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 9150611975841031946284) (lf 16040452267) (lf 16040452267)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 891813891221798932) (lf 3195139) (lf 3195139))) (node (node (lf 10182981059645083369476) (lf 7895981168451274506268) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 1080983764853276724) (lf 12953526455) (lf 12953526455)) (node (lf 999920078253867210) (lf 1103512763877933126) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178801) (lf 909835981346619424) (lf 3178801) (lf 3178801))) (node (node (lf 990878240020267148) (lf 9150566931048665137180) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377247941) (lf 1035944469373550650) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681061) (lf 7969741112153366380552) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539307) (lf 972881985465417790) (lf 3539307) (lf 3539307)))) (node (node (node (lf 2483134469) (lf 100064618266676) (lf 2483134469) (lf 2483134469)) (node (lf 1333088032240467976) (lf 1008900880973856812) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16040845519) (lf 8855464093750886432854) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7453250294686092181516) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 963886874261880843) (lf 1302673) (lf 1302673)) (node (lf 91882494649641645491159056) (lf 112155286782004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610110881943) (lf 1103473178505953306) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 14429708439) (lf 1116978477548339228) (lf 14429708439) (lf 14429708439)) (node (lf 434221) (lf 1117024657037197364) (lf 434221) (lf 434221)) (node (lf 1826911) (lf 7010429355525432049672) (lf 1826911) (lf 1826911)) (node (lf 3490121) (lf 999900283352629284) (lf 3490121) (lf 3490121))) (node (node (lf 12819095703) (lf 1008900880973791272) (lf 12819095703) (lf 12819095703)) (node (lf 127008023044291) (lf 1026943867054456890) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007335) (lf 999900281473581064) (lf 15504007335) (lf 15504007335)) (node (lf 3408249) (lf 7969885260326791331908) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 125351036878859) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 1026915279751823404) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1103463281693196296) (lf 5704933395) (lf 5704933395)) (node (lf 2040055) (lf 8191246158425383026700) (lf 2040055) (lf 2040055))) (node (node (lf 3288473613) (lf 1026943869403299936) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1035933474257109044) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 134706147213344) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162391) (lf 738675003700281370) (lf 3162391) (lf 3162391))) (node (node (lf 101165137297544) (lf 1116978477548388380) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115624272048) (lf 9150539923744552026166) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038111) (lf 7969669054559328321544) (lf 14967038111) (lf 14967038111)) (node (lf 3490133) (lf 891813892429758502) (lf 3490133) (lf 3490133))) (node (node (lf 11208532131) (lf 864791188308672552) (lf 11208532131) (lf 11208532131)) (node (lf 729097) (lf 8412634137495366893632) (lf 729097) (lf 729097)) (node (lf 136355549855972) (lf 5534689831825006821388) (lf 136355549855972) (lf 136355549855972)) (lf 126452897726475))) (node (node (node (lf 352267) (lf 1080963975187660854) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 134699569905676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 101165002129428) (lf 16711884985) (lf 16711884985))) (node (node (lf 1812127763) (lf 774704900767809564) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 1026937269984591924) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 1103490771766001706) (lf 16711885013) (lf 16711885013)) (node (lf 3178789) (lf 891802890870751264) (lf 3178789) (lf 3178789))) (node (node (lf 981871590588432522) (lf 8486421093999130017820) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161633475) (lf 1035933474257109050) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 972852292208558088) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 7305703380186586021930) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1026926274868150312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 8486511185782886891584) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (lf 85771235967004))))))
set_option maxRecDepth 524288 in
private def p29983 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a40a440a78106029a052c083014902ae04180aa8b5719342d544a18c9e128224ec64f093912663278498893f193c24f46818c961a020bcc08502f105de042817682fb02140be43c780da0f1a1e4c06d07910f0e03683c2a14f021c8534ffb86f23fea87ec04d1fd108ce0358232a1f71bdc0e55093a12601d287cc07d01f6060c0b7508f81ca423a87bc5f90d113a1e2fe82749c5738ac0c281831be938ae71581891d0d1c8614180e906b20ae238ac7210e291b462fe84148d971b4421385670d961f2c379874d039e0ac422a43cb80da0f2a3a3c7330e8d43d635f86eb8f961baa848c9670662254a82bd05704491a760748081212215a434e86caa1e703e409750f1831e0732877c62305a543b60fd8fdea1d7077c874c2a321bf01ac86f50e783be082a860c13902253f8e0438fe280f3019c02680788da303b486040b98da202e2848c4232121439627b8576a1c7008400c8078a1c3421c04850b9853242e236ec7a50db9437e2e2822ca1bb035c07881a0a0ab0a1c82a47438f9a1d0a86dc0870526035a1fdc08907f5436616580d6a0f702e483d8130a1af03c486b43ff81120ffa86bc06b052a035a869c1af00fa434a86ac2f50e15434e07f82f50269434606182d4a19f00d4048505ba0b602e236ac6d50171433602f813087df17a41f750cb868e072a864c6cb0171431e82b82208f6b1f3c3da8632a18b017c11b803900e9430e35b8722a0ff0d6415f506586ae0b52385c05f20fe1ddc385821f001a0014832507f80be1aec373907ea183109c05c50bf8dc61bba836c011017241b434f47198eee1c62839c08720e542ce0f090b2a17b078413b473b8e661cea85dc35b2173188c16a5087a10e02e285bc05304d6078410246cd8d9a02e2837c32d017241bc0b7509b810e426a85ac0f1059d42ce043826704a9424e84981caa1630ccc5e64247865a091a827c06b209d42be22d8480a15b01fc12350a5a14a2b32855c335159942a61998a62a14f0a4c12b50a586622b825c0c33306722e02398c7cf0e61428e02f80e3034e072c09786e30ded42861648204a13f1d5439986c88d8f1c643bb86c6a13b03c413782ce92b70ccc4ad5081810603c413790808d571aac3aa509b83ce0a6c12b5099852a08aa388c7b10e211abe357875ea09f0a54827477b8ef615aa3b5c7cf0ed5425e2b5877b0cf11f063e187c08da71b4c05c47598f9e1d62842c0ef210942560ef8204922f0ccc48b47138f961c4a383c7bb0e0d424e37b86b78f761ada847c0630472423a09ac061017241ec09a509181da02e2847c03700e91b063e686c08e3f1c7c15d505d8c6641743c0508180a60292382c07f00c6076484082490e0a42363e68714a117018c8405089834a061405c808f210f1b2c3e586bea10b020c02480a4a1070124025819e8d5702e435586d48d9f1b3c05c47378f761cda840c1d9044141fe03a8003025d1c9639280b88e431f34390507da0f602e2352c6a501711b8e3dd86e2a0f71b8c3dd86ce8d4b1a9436847258da60af4353c6a70e491b7e3e586dea0c3018401c80e320a701d405c90530d651bc63d286f08dcb07ec61d46a58d4a1b940974703a0c21c0a83cc1ad025d41de3e58702a0eb0c7c1b246ed8f9a1bb2839c1e104ad41c605c906f8dda41b63e686cc8d3b1a74835c6f30399416e82d86d282f702140bd5069817e0b3a833c6e50f4a1c22832c12f00ea418e36f90618f961aca82fc6f50db31f3436c505d8fa21eca106c08704193fe60448ff8a0b7087c82cc6a70e151e5e3e78796a0af1c2c05c86a70da5083614e8252840f081c00c820c82ff02140bf505583b2087a0bfc10902fd1c7e05c871f20a71f2c365505180d60a84827c1df04551ebe03582a103be08b2356c6ad0f5d413600d802f0409412e07982d2a09302140bf472f8ce20c7c0a082e5062d1ac6358872ea08f193c2788680a08b07a40f58648a03314ec80c5043890641063af86790d5f1abc3e3503f8132107a81ec6530ce940ee3df87278f9e1c9a81cc659077212c281bc6650c960c84340503594be0ccc520503383ca00c2396c7d10e5940c6327846709e614e4093849aa05f0ce4520502d88b6120a815c2db042e0be23dbc7b70c651d6e3e1875aa053197c34a47698fa21da2813c53503394096319876d0f861eda811c7570ec31f443b0501ba0361922810c363203f0b3416280d6a03b1884344501b805600b42c7501981320672127c29d049d405e14d8250a02b14dc2fc839f08291dee3e087c30ef5404e26e901188b21202807c017005a0ea2806c4cb098a044a26ac37909a9402e044843506f20ffa804c43b0382132c2b0500780da0f1433683c2a00b1e94372500380da10d4800c3c51fff16f42e386489ffb0324067803083cb078c0f286489ff701b421a83c29ff310dc1ff4ff7887e035a7fac53308353fce31e864309a13fc621184548ee71f2c3b94fef8a66107a7f6c5fd0d113fae325865f0d013fa603380f300f13f9e033807889ab022421a83f6899f135431f84ce9fcb14ec3444fe3853e094a7f0c3e50bdd3f7e33b85951fbb1efc3c1c7cf0f053f6e29986889fb3191c31f81b903760c5a7ebc3e50a1d3f5632b86789fa725c419b8b829fa311ac23680308467079c14d82329f9f15047e6c4610a113f2e27284ed17dd3056225844f1829) (ReplayFast.packedGroup 6 0x48ac08a81492062222443b8083010a195c0ce852f0a6a224444b845b09d2410a915d21d0fe248a604180850331489e4418339108d48963318680a447020c042814f0331488606380bb05a5487e33184f90d0148761a088469cdf39bc0c68e12a437060c0c28dee9c5b062471652198536079c1165063a0c604ba90bc2952425284e02a80a89407284c1c88a028c5f18a431784b083df07b40f78648a42b01fc13f86d2a427077c116469b80c6075434d521181fe41ea907c3f907fe14b48dc520d810210ac3bf520b8aca152272bc403080e395a904c0f104d202a2903c1bb02ed481621e83c8a40715f47ef520188b6142a8ffcfdd0ced47f6034806d099d47ee21e86928b9b12ec1be86930b9a0f128fcc035080a023a8fbc7330e3547d62f48608a3e7021c14e80d6a3e30a8411551ef821e47b62ab9048a3d703e407f8de0a3d30a5c1aa51e7821e41228f2c69f0d6941ee030907aa3c7016c8f0c5a70415477e02d8030a3bb162c8edc66f0c9142b616385fd013609da38ac27f05721c5485651d981aa030c8ebd0e3045947560dc81090291474e21d83c8a36310d48d851d1834e41f409951cf83760a741aa51cd84e20b5e07880a885a30b5c06082d0a39714ec05181a0a39314c42bb51c78a0246f28e2c57b0b29470e22c84db090547063c58780a37f140429a8570a37b14d42bb51bb8a6212628dcc46f0a4146de0818176a36b11a424c51b3864a1a028d8c37907890ec62c987850f310e9e1d3801b076146be02a840f06e60ea28d6c52b08d2126a8d5c7590f06164c3178480a35311643ac8480a34f193434451a588d2127a8d1c1410ce2135a8d0c4670939467e233849aa33b0e7c2d5519b8ce2050427984d0a3331f1c33c51978f7e19e28cac64d21ed464e2c48587006146462748481070a107a8c7c4690a3d436616190d8a31b184c06b518b824e126a8c4c2a50c31461e1648362913b056c0cd486590ca0ccc44e51858592189a8bec08100fe45f28c1c67523031f043cc517f8eda1f0433c517d8afa17c28bdc45b0a1d45e6040842d0efd45de00b8204a2eb14ec80c80d7010606728b9c3710785446e0e5911b011945c602a80a69fdf0fec1ff83731fdd45be02b820aa2db00f403080dd22d21ec48b5c6df0d7d45a60c6808ca2cf193410551658a6a06828b1c5290a6605e400b80a6a2c30124053515f8aaa11bc28f515d837204240bb515b8bfa10728acc6690d29455e14b912505a54556046911b0399454e0799151809e3f9a8a7c1b305ea04ba8a6c5a70755452e0a484bf02d145261b884cb222d1b1e14381d90d8d451e0708041080e02428a2c427084a3f128a1c5372283193c344513f8a721a2289ec66b0d2515be2a7856ea2770df41bd8648a0df01fc144906ea2730ddc1d451378f421db428451358c221a4a899c45b0a1144c614c8694a25f07548628703043d44b6334854f0d2d44ae1ad8354a0d71b7c8355129837e0a5c1ad830506a943be14c90eea24f070c1aa51258bea1a22891c5f704f1448616980a90bea3f927fbc1c31fed447e2d683c4a23b0734047911b8d821bd2189c313061a19227fbc2a51fed446636d86c2a22f10ec1e15115880e023a889c53709354446017820aa0cf04c48338224a21f0dc41d4510d805e0eaa885c64b0d1144263bf906aa17f04c485f8170a1c343841aa51078dba1a8a882c0210409440e29b8688a20310f4879c371078943861528692a1a719a434950cf8b4e0eb2866c7670c6543263b48508a007023480186c2a18f0dc41d646c7811a1b1c12450898ad207321bbc37706ea192283fc07520c641e2830c6690a9e1a4a801c6b700e9400629c819c8fa3116c1c7848086370ccc08d4315862a190418d46cb81da1b2a3e7c07b21c11f3603190c68f97037484447c380da40023ddc1a720c11ee61bc9002848f01fc12347b7850641fa1f7c08107dd1ece14690d28f63069c87947a9834e43323d3c07b219d1c1614387048f4b015c102407580be01d20b7c07d02dd087e031821e812301ec048424980fe09220b8c07d02e105ce03e8172811b01ec04643eb81020faa1ddc0650775088e0318222844b018c112422180c60882098c061026104ce0308132825f018409743e981020fa21f6c08107d9023e03d808e849701fc12547a18f861eda3c7c7c30f1d1d963e187648f0b1f0c3c247498f9e1d22350c7bb0d411b6e3dd86da8eff1f2c864469b8f961a6a3a0c7cb0f411cd63e587408e571cd4395471d8e6a1c723bec77f0ef91dc63bf87708ecf1dfc3b3475f8efe1d7a3a5c77f0e951cfe3bf873e8f371ec43cd47918f621e4239ec7b10e791e1e3d887868d531f4435447958fa21e523c5c7d10f151cce39987a88ef31ccc3bc47558e661d523bbc7770f4d1dd63d287748df31e9437c469f8f9a1a7a380c7cd0e0118ce3dc86328d531ecc31940118d520042351c6a300211a8635080108d3f1a7c008469b8d360042849c0e300be424a87fc29d04ad41560319054a0f303fc0309078a1f3069487c509980d64262823c663208d405e0439016849f021c12743f781120fda056c083015902a604180a8845701ac11543f981120fe21fec08907f908be035822e845b01ac116423180d608c212bc08704ad0946043825084a7021c1294255810e095224dc64f09350f1603683c48293)) (q (ReplayFast.packedGroup 6 0x4a5c1d6811509b2019c22788c111be13e41c988cb08b212143ae87570f0e1d842c9862f07aa36da47ac8e711ea234c94cc4592072408c8e1529780d2019c0af529580da019c1e68db8a52301b4948929387aa0f6c751529180da019c6a0cd43079a3502413c5db104d3f261ea83db1f41376e01180130b460eb243ec2f510f921fe2fd8688907f01b40338ddb07aa3f22403c87f1fd60c94191883f100d21e62ee8827889e209a41fc06d00d6004c010883f07aa3dcc43c823704163d2a41fc0cd017a01ac03380130042367c43c820b1b1e08d46d782d50bb620fa43fc87f1fd60c94403487f90fe4a3e1928fea90ff21fc332928d86461a0243fc87b0c96033405e806d00ce008c009802110f2082c1e983df07b237246c683ad075608d429b8dad05aa189434448798bb2177443c844f10fe085c47a505d85b641727abc06d00d6019c6cd8f299e5208ec7ab487b80da01ac033886387a60f7c6cd483f907e07ec43d821711dd20fe41f821710c54a2e11a82371b5d4a2603680671bba16c46ea505d8af6471432d905ca50f01b4034846709a521e643c821711c54a1643c88e3042e207a941c759090d204e29c853b0751201e4098339100d4a062978688a4ff361c11a8da8a4fb08e411b8f30a4f701b40338db9046e3ce293cc3b907263e8293bc06d00ce36e411c8f8ea4eb004c010820aa19b19648669038a20717d488152738ce244ea938c2810f99498e321864703e143d607081b10312141c88a90f524c549be29781a0a4db0754935c28f044149a621e83c4a4cf172c9095265881e0dcc1fb526381f606240b852618cd61a5292fc51b209148de822822aa2bf141c0b950bf80c206d4369471b87021922386c28704491c1629683f322bd0ade0d680ff030642fa159c0ef1fcd0ab603285b1010217a40ec82ad0f9a0884382870d05661ccc30342ad855a092438d908d0e661b3415b8606855b0abc15692370c0d497619c8acea4b714cc2b95259833a459492bc1032091495621c838107f1494e277856ea4a31e6c2f5524f8696493618f8360a49701a40338160a4931efc3c18592a48f188481452458c1e490e3338692a47f119c91ec6710c9148ae23583aaa45318c4177521d872640ee2be85929f1305043388e7e9e7714d42b94efb8cd60d2c34b4e7f88de147c8d884d68e530e442c9462d8c5a1e1c2ca86290c6219dc81d82ee8c5b1ca43e282ef0c5a19da454c393235522960ce819b00a202a21d8c57d076217aa44dc57d0f021e542f548778c0215fc2f548678bfa028c13b484389fa46b2405c84310162042421c86710862042433c81110ee0ccc433487786521fcc06380270456032405d80830052021c10b88770bf609e42d38079078a36547ae83d11ebd21de3f987c90bc1211e7a88f610bd23d9a405c333101520463f983290112020c043884710ee09e42fe85fb1022221444d81fb1e761014717487790ee211c16d81f3114a22a432b867706821efc3f88727245239b608a82ee914b1fcc3e488a51cda113c44b483389fe1a023f9c7f3247a20ca448d22f112139b628083291fd538ee1308e3a9cc707e42cc4e578112021429785229c0b10142018e049c4b0a1c3bf4e0f85d219223f9c3350fe51ff629987fc9bfb17fc34c46338c6621ce3af848090a717cc344482f87ca3f3a3ffc53b08351cae73f8e6d030a37b2194c01d064a21cc91f83290e551ff62fa8e7c86530ca43f9c333105d0ca64218ee3018e009c115835b10a60ca4912916f24510ca642e85fd066e195c0448083010a1ff43f987ff0cee15f43df87830b26101c72b83291bf921760418015010e009c105827890a73b8c063802704560d6c04180850c9a17ec34488530332383c77d4853822a3e2432b9027200214bc429922b10b9214e33c87bf0eb20ccc429902d10b1383e7078e25065a398a771c083010e09dc13985fb20851f26041808705923b8a395c32510e621dc91f88330e5648743f8472ba44a07cc9148115108e0b6c177872b0f9248ea920c68704ed48fe19a923ca003020c0429000a47b0cfc423523b8cae19da91cc60b246f1ddc3694e139cf206146f24dfd9bfa383417a8e129cc7020c0428e631c4939f60448083083538862be85949c1f021c7078e21030a062473e4e219c1e020c0438de90306388291ac5fb041548ce1f28508a45f0224042852b245d21ce43988a8a45f11a429252258106021c042922504f13abe00a80270409398e91782f51cc63abc0c68dfca46304b417d45bb8b761922917c083010a3b84734818d1c1948b68b382789dc717dc13b4e6b8f0e164a707c083010e02147078ee3031a39aa911c0c701760b5290dc27920870054013820a9113222433b4ee781120214737c46f0aae149a712c083010a38947374e818cae410a712d21b1d0206247124e6f9cde3b9a42ec33310b9410e17d867911131ac43e4401d803a22247c4c3371df70ccc3f6401da08600940629223029240c444480c9018e0074041808522ea409c0ce852f1df5210e19988429df70ccc429884f10ba2164274886d0112021c04283e51f120cac77d522b89d20ccc42952258d0e0672813c083010a409a821c889004a03149118149010602140cc814d244a21ce1998872911300940628149243a1fc4911922b029a222491288a8911348743f88025018a) (ReplayFast.packedGroup 6 0xbfc17445af80ba06a414687d30efd15ae3268591094601b402e856b0b5e09642d990c51e9a3bfc74684bd096e03e484786490f523ccc37086c10f4e1a2c7188f43235e0ed40408f488d170bfc1ad83268b6701b402e86b30d6a1b7c38081310266001c001800d01f21dfc746821303fd16be06680bd00da16bc35990c51dfe3a348478f33059e0c7c1ad87d51e8516be036805d00421b7c0988133000e03e417a877f1d420a1c1278e948ad701b400f80210166069c77f8f23046e12f425b912f0c92117e17882e888bb15e42c9431b84360f6c1ef80b1088a1144242831a876b0bd414691d08637128c03680230026056c7df8f21076a0eb418d83aa876b01a40368edb034e01ac7b980210b22169c7a58237007243140ea86b30d6a1b7c38087a9026607fc00382f504b21eec7dd8287049e3e1218dd287073e19b42f1421b816201b4033821b0ad235ea10dc44f089202c4033806d1bae0c6c0358d9b00d235742228451090a033c065805d004637540ad8d431af603e40d3845d0946140c2b0850508d214ac24f83b50d4a1b3c36686d505e60bd43a187331b8a1a446ec86090c1615fc10d90cd08c61a841f4803d1ba634bc20783f8876b01ac0368067076a366a22ec06700da01a46ae81a701f201ac6cd907b076b0a3c1468dd90d22371218dc06700da31cc040807d0fae1f846e98d6d0bea147410c421d8bfa028c20f40b1888a113c24283d307aa0f3405888fd0cf61efc3e387590efa08744649013090215ac22f845d08b6237418d88d300d2019c2ab8d608637069c09886e90e760eec2d685e4843b113c0588449116e121429b864f21ee179a058c3cd07aa0f4c222844908a2121406780cb00ce02c46e68db71b9e087418d84f30ac10c6e234852b02b6127a15bc0cf004622aa10ec067079a01a41ea8d5b07a63734281815b094635e494881a701f204c43708743043a141415b8d6b0a3a372c1b583e8843b019c0348d5b034e01ac6cc80cb003e08748248d6a843b01f43d992111b860a3c3488dd081630f54222844908a21214035806900ce008c00988c511ea0ea41d6864d0d16140c25180b11b2a36fc6ac8879100e155c10c8d69023f06b490840b191ea1214345850308a211141ea86690946008c00983ad0b4e175c2cd864d07522314035806900ce056c3bd84b70aae192416c8219023e02c469c8d331a6a16bc0d387b3242234fc14781f58d22352a08fc06b00d2019c6b88d4f1aca16bc0d687b3242235dc14786911b0502c616c802300260eb42d385d7079a0f541e9844508a201ac03480670162354c6a885af008607540fa8d4d01f6047c14782811ac6188c6ab42198196007c7f2817883eb032c0348067003e06948248d4c823f017436686d50d3e1cec1da821c816301ac033805d01f2069c09886e90dc61cec10e83b50432361405886cf00f6020469491af1b3902c602181a701f204c437086d90dda4014065806b00ce017400f80b10d46047c18d82b72092359a08fc043103207d408f431b88b612043ab87690a16060c18d90f8843303e4098900505b216bc10c907a843b231c47b83bb0cf60dac3de87692266236a10cc28d00ce01741da821d042a0864351880d00860bfc6c445af810201f43ef87d90fb645ec2d785b308b640923bdc06b00d2019c02e86931b4235846c08d490c46069c07c8db111de04c414087d320f91a2e011801311ea0eb42d385d707aa0f4c2228451089e1214033883f1b1e019c0358d9f00d2357c3458d250d224a243ef88f710fa19ec0d3877a9a4b01ac0338d9f03aa01a46af805d1b8e1a540d982f5051a188c6d782350fa6416a47ac8c507a6033c065864f11ea20fc69288fb0ac121f603580671b3e01746ee9289051e48e2345c06b00ce367c0348d5f0cd61a2c333868f251221f46e34d258cd24a1a47dc52b0d111f5602e82f5051a1f548e848f5918a12448a048ef80d6019c6d08d91046a36c2468c8cf1a6e34840c28d34919f233c69381891ac9233e0c681831a49231601180130bea168c1d548bd811e446408e48ab8bea0fe243cc06700f602043eb8d2b081e36ea403c28f050237043118da8890b201c242867f107a13fc06680bd00da01ac0338023002622ac6dc8f5f1f920eb42ee887905aa49da455c0cd017a01ac033802300260f541e68d951b6e0eb42ee88790b4e0b5493f483d8cfe01b40338023002613fc27c88cb1156176c2ee883c9157207c45580cd017a01b403388e705aa0ad46d483d51f1d20f647183ad077220de7e48db8904f17d447d4485864a201c27f88270bba176494b8115100e13e441b84851182113c4644485900e136447a844f090920de1ed9294904f4a5c08a88072536408c0118013075a136432580cf019601b403384f9106e176c41388c911e2234c224839308b222dc241875d0f0e398c41e85fd0d1214b42b08dcf07aa3f0241bc80709f24a5c08a929b2046136441b88ef119e4a644624837a52e201c27c81152536008c00983ad00da019c01088d1118e22f446483b9253a2064104883703f23d141ed8d8c91a3201c26c8393090e1d743ab87870ec2234494fc57b0b2523ce22c903891a323cc468529d85920d92479c80709b2116481c921d11e5408e40384d91182237c47384f90726176c242c8cb11c6116481c902309094a6e0118013100e))) (q (q (ReplayFast.packedGroup 6 0xed40fa806d0046004c317856d02b613f47e483ad1bb6469a345c3d51e3118be03683d502b63eaa231c02300260eb48ca83a8876b1f4c24288e908c618bc26c83b511c60ee432988cb0cea1efc3ac87cb07a21364279868a8f9718bc0fa815b0fa6121447483b511c618bc26c86530cea1efc3ac846303ea019c1e68db7092a1a2e24388c0876b18bc26c84630fa612143ee81f500da01ac034806700ba008c00983d50d16056c24a87cb1b7e356428183ad094619b46ba85d70b36239c2ea8453084a0ed43488db48d17118c1ea80670d161f7e1e68db68d1707d40ad862f8d1618ba3ecc64f00da01ac3df87830fb21754324860f05b2239c47287b5089615f4457839f11bd18be23187d3090a23a403388c109d61f7c31783cd1b9918be3e9848511d2230427583850c5e19ea3efc3d508c71f4c24288e903ea01b403384630d16230427587df101b37541ed8fbe8fbf01b4033815b106d1cde036806702b636e2231c7d303ea1a2c24288e900da019c01088c109d61cdc23184f48e6f01b4035815b1ebe02c493d881e8d171f4c0fa81270ff60d0442d44639baa1146228873708c513d6036806b10f63dca231c3df1e9507d63e9806d00d6019c011801303ea3a446a1929109ea118c1d585a70fbd118e3e981f500da019c6a18e9f07be3aa433f84f511d21f741ed80e7252201ac748805d101a1a2c1cf88cb08c6237a406c06d00ce350c948806b1d2202c43efc7371d1913d60fa806d00ce350c1ef8ea92522328427a8eaa8c5f4a0c3df44638caa19d43df87bd0f061d8431784b10b2e118c232803903aa4794862436d80da019c6a183df1d520db49484737846e207a0fac3d503e913d62b684fd0f510db6011801309fa0ea20fac0670fbe07d424284f50fc107d63e980671a921f7c39b88e90fba128c0358d3900d234cc02e842507a634dc0d380eb076a0db40fa8d3e8e6f01a403384f702c10dbe033806b1a72033405e828f051a0a046a58d3f217634ea0edc1dd03b61aa21b6c5b1051e1b3c39b83bb001e0dbc1b6813505ee0bcc403c6750fcb1aa43de47df80ce1f7c69b47e187a6351a3efc0671a9201a462f81610fbe15b427e87a925211f7e26c806900ce34cc0d3806b1a72352462f87d3019e032c036805d090a1f74465856111d2140c1dc84a9095e0edc234852b11c6127c33380eb0cea1efc3c187d90c92175416c86910f6a34fc0ee828d05ea415a3ecc3850af2166c2c988de8fa7158c03847398e721cdc80286cf000e04c23e5c06b00ce367c0ad8d948efb190c31e84d28e7f1cfc3e3477b8e8a1a223b4c5e70bca16142d54745819a02f431285e70bf60b4a25ec07d0f95117e14690d488a3169c8b743e98a6e467a18dc03520a502c60118013219d01c6242806d00d601a40338023003e004c0108451016201c46858db91ebe3b3c7d583df1f923ea418d8e9f092a140c1d684a3097a12dc788859b0b4e069c3248f39218a1acc36f845f02650c6e038821380d2019c08a815e82e3169c93a4071816201b403480710efa3b72038c31b090a113c22884490162086c3bd87690a060f6c1ef8445019e032c03687d925223aac74284910ac214143e98071001e000c07f8e730a3a3a9c1f487450e8e1adc36487df011e37ca038c06d1d0a069c0358e9100ba008c0098021042637cc0b890c50fbe3a3403885a7041245348e587e482e314140d3806b00da3a4402e86b30dbe1bac8a781711d4239cc348851d1d5a3a9c14791788fbf01ac0368e910026008403a90c504723a3474c85a704de0822109c07b006a023c36186bf0d6e1b8c3bf8075042604ba3e9c64f00da06043ef8df3030a39cc28e87d3073e15ac20d47df817a004c3edc7d5014d1f6618d848508a21124058821b0ef61da4281847b07b6032c05e806d003e004c01b80f90efa3c8c7e081a7091212443eb8e5f0fb206040c180a71df2103c28f81788fb301ac0368f75006e033408e86db0dba1bdc35c81cb218a423c1ab8f4d213a3e623ebc18d11791df610d831b090a113c22480b10ef61da4281864f07b60f7c06780cb0ac211a4295849f0fa60e7c3be47d588261a223e9c023002616bc1d547b38f663bac0c48e288f6706340c18e168ed30f6c1ef80cf019601b468e883f1f7e15843b491ad0a5a1ea66ed86888d5f19ec35790128ef70c6c06780cb04360f7c0ad883f0ac2113c22480b100da0f6c7df87690a5a3474242877b0efb15ac344477b819e032c2b0852d0b5d1da6036806b1ee6008c00983ab0b4e3d2c11b88148d471b7c09745af8c9a1a242fc85f3116d15ae2fa882711fa23c42be92490cf50c6e251821b07b602c4222844908a201b403580690046004c010831b0d1615ac1d692911da63dac07c8f190f521b8480286c10d7243148478f451f2a16bc104468b80d2019c27981608ad71a2c01180130ad60ea2345c4a307b601b40358069002600849488ed31ed603e478c87a90dc2401436086b9218a423c7a28f95040a16be12c826f0f4e39622b5c5f90c9a128c24280cd017a01b403580690b36169c925856b1d823dd47818e91097a12dc01b80f90c921ea437090050d821ae403a8f570b5e0c7c16782590f4e38dc2d9c4110d1116be00f802105d115ae2d3859b0c9a01b4034801f004215ac75a8edd1d7a12f425b8237218a192435985af1da2) (ReplayFast.packedGroup 6 0x5e41ef818d01c601b43fd8e4f1cb2322472e867f10b61dec72387e3047243549038e5490b7008c009852d103312441d447fb80221fec05e8013014e02942fe80cb003e05e4296806d081e21f434447fb817a004c05380a50bfa032c00f81790a5a230420a47e380da007c140828d240e3e4a3ebc183030201b405e8013198e1ecc77b836d014d1d9e258876723311f1e22287fa8427084c0fa473f851e0a1c7c344ad90b601b47ab8447846e3cca135c01322090046036806703ea00446bd826b0ac6019c03680691aba069c07c81310dc61bdc63980cb017a004c07581cd030206340c18d2f1ada029c05291631fd909ae033806d00d235740fa80111af6069c07c81310dc61bdc0758445039a06040c6826b1a5d11162b3807084d703ac033806d00d235740d380f902621b9c353900500d6366c05e805d002602942228da704d609a422784471b5a1f7414080b8888b03ac033806d00d235740d380f902621b8c37b806b1b36032c00f807f050e41ec22281cd02ee0aee0c18d6c84d702f400980a504b201ac03680671b3609ac1348d8d1b5a08d414080e905750fde0c683f684d702f4009826b01490fde06e808e83bb19c418e401180ce01b400881dd1baa0f646e4857705ef008c00985311031077626c806700da00440fa80cf019602f4011801f002613f428081dd0ada14a429985351bae05e41d483f7014e35b46e48dd31a5e011487a41dd83ea019c03680111af631cc05e80130ae61a2429f8ddb1b9207740c0818d1a5e029c2fe80a483bb07d4022806700da03ac0348d5d034e00442b180f900d6366c02e81cd0dee1b6c371811d0f6211641c482f305ee12c43b187670f6a1f1c0ee867b0fc61a82253c53322490e2e0c6911c842b00f406e87d683b7190c24f401180ce01b46dc80691aba231c6ea867f00ce01b40fa80691aba231c6ea8d7b1192159c21384a7095a03ac0d384a301f201ac6cd81150a0623a439f8385008a19d43de81db0022239c22588af0a6e127c23485e7019e008c1ff901480231f7402e861b0022237c2eb88e3250a207c17882150d4900461c8838b08aa1d5400848c980da019c0348d5d118e375425181f5022a033c0658dd7090a01c42b0850311d211a42958655093e0e1439fc6750e7e0f82463c4a509c2139424288e8918b01b4033883f9af20f346bd4463879a34b2228c3cd1b5507d623181f500da019c22887df1b71114622881f502b64a42365c06900ce0f346ad45af9b36168e1e68d9888c70f6c231456b84c20242231c3d503ea11440368fa102b63a8a229c5450ef21ba20fac4510026008c0fa83ab0b460ea424888c083eb118c228815b03e90dbe035806701d635c21b6c4110fa907d60fa836d085e118c034806707aa34cc255856b06de159c69b436f80ce20fc1b780691a6606d4200805d08a61aac0708d21082216ba355c6ab08a9114e22986ca907f01ec0408d21081e3512365c06706de01a469981b500ba20fc36a456b86da0f54231806708a219fc0fa80691a6612ac0118013075a15ac46b84910e6e0ed447384ef11a515ae228802300260eb424884630cfe0e1426c844f0ad645021b6c46308a207d403688c506da159c742436d80da019c6a188c90cfe01a473281b5084e039c0358e9100ba008c009836d118e1b3c36a86b70eaa1b2c1d5840108aa235e30d85e68d97169c46b436d80da019c6a188c9084e01a4732806b1d22008c0098e850d960eac1b685a70fba3a3411b87ba8d9701b40348e6500ce350c46481b501ce01ac748853f00ba100429686cb1be6103c753851f241a11a435980b111af431474646cb80da01a473280671a8623240da842701ce017403d80350daa02e43e787550df21b2c22a81cf1d32186c1ab8620919301ac0368e9105020a341478e991d423ab41ad86230c41231e067806d00f602046f992651d4d2316231815b08a1118e228806d00ce118c24a88279a7a0f5474f4463904e118a460c7370d1122f6374883f8ef21522413c73708a207d4036802300261a1c24883a90a6614b42058219104e0f547d38ef50a0e235c2b38f10904f019c3438023002612441d487370a5a086420585331b7635a428388d70ace35d23f0c6550cf111460fa853f00da00843f08575107e209c27a83df1e420f6c2b384511f7d20fe29f857507a60f5441f48b781ca08e4140877f20f61acc001807491571acc03a47e180da1f841ea83df1d511f8603680670fc2350a43ec3db1a2520fe29f91fd00d2019c6bf8d5f0ace12ac46548278a7e47f4036806900ce35ec6ea85691aba129446541f5907e0f540fa43b5918a1a2215bc1d90f9907d60fa83b5056e20fc1ef806d07b6209c7df487b850e422a43cc237225d216e15382391ead20fe15b83b503ea01b4033883f1baa0f644138dc8907f019c1e983cd1b9a209e2bb80230026125c40cc53307511f4e2fb86888f971c1c11047a9846a49c239bc023002618be327864d07590ade31781f500ce0adc0ad8dbe8c43033405e82d4856f07d41da862f0e6e019c2b683cd02b613f463687a91b6d0ab6212806700ba1f2c6d2807f050e1dfc35f87d30bce188415b86251ba2372c1568daa8fa7033c05e80670046004c2fc85fb0b4a02a41fc8d8b1a5a372c12f840501211f2e066802104a217ec2fb85e68e6f18bc39b81f48c5f)) (q (ReplayFast.packedGroup 6 0x106a038c213095a071c27e84f304361bea02ec01103ea084c25681c7055a033c212873700d6019c038836f1ae236746948445010209ac33f805d0ef6364a02ec06700d635c40d380f9003e0174098907b0dc60a0c37b8d97039a06040c192071acd0176135806700d635c42558da100ba0a0c1428d970d22368a02ec1a70e6e03e405e805d00260edc0e681810fb501c615684ad00e213f46ed82f70c4101c60fa84ad038e0ab407c8071094613cc06681a701d6111409886e30dee1032066cddb0e6e019c693826b0d1101c600884ad038e0ab439b8067019a349c13586fb00e2113c25583b511a51bee25682ad0426004433f85030912136446588e9077212bc254867511c6199c3ec44858046004c200844908960eac46588e70bae0ee447140cd802212b415680230026111446583b9095612bc25488e3090a140c066840108960eac2eb88e6819b00440fa84ad038e0ab426c84450912238c3ee80f900ba033437d848511d219d40338281051e36cc2e087d8819b07d40088445115e03ac0d38425022a063c3e381cd23961bf406687550c36115237dc0eb034e0edc206c1cf067a0732205c5050ac1033e011840b019e0fe2205c2ad08161034310c8c1055905c601e806700d635c4140805d0f9e09840b88d6e8b4714740bc4463834e07d401e80dd088a0e2a228c4d70a050af610285aa855b0ab430d8011038e168c033862108a20a0446280e9034e07d407c801f079a111415e835706b2370c3fb81cd0302060c9038d6a857b0a0407481a700ce017401081cf0dee1bec1db86e30d4e01fc8a782bd1b4a370c12c824e855b00440e385a300ce18842288281095a084c46280e90cfe069c0fa80f900ba1d1423187fb079a11140e783b700fe00046d282ad216e1da23fdc067038e18840088451118a0d641ab85a3050203a40d381f50196007c1e684451b861fdc0e68181030605dc6b547f7834e03e4033805d0dee0edc371807f00fa1ec46d28d6b0fc70bc48e747458022071c2d180670c42114414088c501d2069c0fa80f900ba01ec0c683b7088a07321dbc6f70de61b8c3bf83b7026118860e384ad042600440fa8067118a069c33f87450fc60334310876904b20d5c1378463007a06343fac0dd22351f8e0088067038e084c25686230fc610c42d185b10c3619fc46281a700261fd463880eb088a1dec3fb807f00f61f746d28d2d0a6648223fbc28f00ba48e23fac3cd00211f8e1e68dd08b4701ac03385a2819b033405e82d28dbb11e432446bd831a060c70d44ad83ea045492543878c7e191c18e426b8046004c2088818838f0f5400840fd836a12ac098408d84c20232008c01103ea01b403580fd1e06071c785826b070e09c4256826f1dfe08dc05e8013014e01b466c8689102a14d4224881e895b0e1c138806d19b21a2420884f4870f01b466c80cd017a004c89080a484d701b40348eb501f201ac781803700ba008c0098e2900f6036c25686bd0d8602340478259080209ac77f90c503aa1ad434f86d9070e047478c86d788f60ea235ec4ad00da38a406d80691d6a03e40358f03006e1adc36d90c5023a3bfc23d80b109eb0f6c78c44ad80da032c00f818109e9071e0fa806d01fa0044065801f038e060425684f582ee1eca256c1f5002203f403681c7030201ac781908f0d761a9c140823901ca02f400980a504b20cf415c41c780da01a475a80f900d63c0c84786b30dbe453c78b86b50e021b6401b811d08f601ac0368f030472008c009802107b61a2c05883ad1dfe16440ea81ff04b2096c1278f0681fb07d4008803700da01ac03480e3038e13d425680b3016a069c0d48ecf1d823b1c1ed83df088a423c11c8ed31db61acc35a86b90d7a19fc83b86d90e021be43aa81d10dae11ec08e800d01fa087c74084fd11d11b5e034806d00d63b04011801301620ea41d68ebd080216440ea8455056207fa256c01103ea038c01b806d00d601a41ed8445039a1bdc35b86db00ea12b436e908f1d821b5c7b546dd80da01a47ca8ec70daf02c407c847b023913d6109844500220f7c1ed87e3038e07d40718037022a033405e806d00ba008c00987fb01f2069c27a835b039a1bdc16786db0dc6472c08e87b108f60bc41d483271f7e140441e44458ac6111227ac7e300220f6c27a81f507be1fec07c81c701c600dc08a80cd00da1fd41ab87f708f614e408e81a10dae1b7484e86df0d72453c8628f428fef07d400881c707b61f8c27a83df0ff603e43fa8357034e038c0368115019a02f402e80230026188416785f70c46472c1d4887d1f6a3f0c344828d05ea10a429a86a5088a1f7227ac06d00d6008c00984f519ea1fdc7b547fb80da01a40118013196e3b4c76d87f78cfe204c3bd47f581c600dc03681a72146072c84982f50dee08dc7da86db1e86047423d80b08fc7071c0fa811500d2019c0b084d900220f6c3e384fd09ee14043fa87f70d5e20023ebc67f0ef5071e0fa818d03020044071806d017a01ac034805d00260f6c1ef87d70ff632dc7678ec11c0e3b4c76d80a7014a104433f840f04b21dec76c8ec70fc60204211908f04721acc35d877f0d4e071c15c47fb803e060406581f500220f6c3eb8179031a01b405e806b00261fec27a8e371ed6029c209806d00d6216c67a86888ff7069c0fa80cb0302007c00883db0fae) (ReplayFast.packedGroup 6 0x2e161998b849a5b0ce45bcc33316f134a6562833115b1349e19c8bfa9a4b11c40184d2389d219ec29d87bf0eb2464267ac3371265008e2bf86530045337633184cc998f199c2c285d497a71d7c3c44bcf84ae00bc1ff4acd870a16aa4b9c341067225ca4d6c93f067a2b924b7c341135925ae1a089aa919f1efc33d48c7919e21da41ac835118d258e1a0833912cd24f61928364926f139c26e8b0a921b11cc32448ff8cbe44d247ed1ab0f7d23de1a0896a91eb0c9c0af48f18036082a477c4390c4d23a633385de890f4104243462d83f618b2473c33317a52396163827a91c32384471c33306722dd2470cac111bf0cc456a48dd8f421e642f8483b8726404a40bc83b102d236e49e833d15c5236610185aa91af0d044aa48d380c24742467d1812079207e41c881e91972b7419e8936919323241a0833912c52326497833d15a9231e49d833d15c123161998bb291832b3c19b893c916b030405f8257005605da459c65f0d2d22be43788a386820ccc4aa486f958e0cdc49a486b907a216e1998341129d21362b2856919b920f64978337158120ee1a0895a90730ce41a08333129520d619c834112dd20865648337126d207e40d8814903b13a426d8b1490370cf4198892890330c9c6864817959a0cdc49d481592560cdc55e48138a6a49622e6c4c10b99202606e9154900707048a54801835e41ba10dc0e304350236074808c819b037406647fb8d0648b23fbc1bd23d91f96213920a896b195425a456b807e15aa3eec1b122bd1f6e327923e8faf038488a47c7807a45a2123c289048d1ede07487b687df10b41f7473783d21cda104c05b04110176078805c87ef00f41fb47b18a7608723d5c32510651e9e03087b08f3f036c3d34485837a1212058c5bf01610ace02482b28f3b0c9490f450d8afe17c2197c265065e14342fb833311451dc621d84bb22e51d2e093849e8bdf0ce41998880865f09941978333113d1436199833f10610cbe199833f065e17ec418432f866617bc040807f0f3e17c43cc879d0f0a1dc4226832f112a1a1c2b9432f80fa020429f850d0e960cbc410854d10391e7e2be88988e971d2c470473183be08aa2f7c5ef0bf617e439845ef8bde22cc2fe833f10711d2e2a688d88e630cfc41a45ef867e17bc2fe88b522fa15f43cc8785065e205a2f7c83b22fa15f43cc878510060cbe0fd859484cb17bc43782650e62020403d85fb0bfa0cba398c82d055e202238ec65522fe3f3a2f7c08100f617d42f9832f90d6213442f917d0f3a1d2c1c8840884cb01ec03f832f10de17dc2f9882d10d6217c8be879f0e3a09940fc8808865f21ac2f7879f0e3a1cc419788648e6317bc3cb87ab0c02187a197c5ef0f321e14197882d0bf617f442f884d0c6315f4394432f865e21c4404807b00fe09940fc87c68bdf0cbc3eb8870865f01f4040807f0fba1f6c2f785ff0fb2210432b86770f7e1cc443586010be2219431886670d2a0d1419788448bdf020403f85ef10d51f6e3cc87c10fb619dc32b88408fbb01f4040884910d61f743cc879d0f2e1f043b887ab0cee187c31586510caa17fc42a86930aae14fc28888568fbb45f442f85fb067620b23edc7970f56187c2ff87d9869649823ebc08110ee45f43eac8650f8f176442f47a983f247123bdc29504611c3e3c1870e8e8b00ac00b820a8e6f0c04117472183be08ba386c64706311bfe02690948df7096c39046cb83b21c3235ec66908de155c266469b8aae46e2310c057025512d626f8459096912b635e8e2d1ddd0bde07982d4806b00d417b44858222497a231c0ef22c1082613385a703c20822223c4690a41111607084290f9d10362c68030876f2ccc1dac333179d0e2e2e1926886df079c80b42f781b6400a156c1bb060a04240a48155209211bc8f68669099909ae7948239088d086e0d6906b20f1084e89e835483eb07d4109891303f6248a109c1f703f224da0fac8ff121a07f448041d1859e17dc16a41c78a6a1f4a058c63d0c6e190c822829504590176134804380aa0292011c7e50ced004e2d8926a8023004402e801307aa01a403383d31abd004e034806700ba004400983d51a9d004e00883d50086017400881f5022a01a40338023002602c4691818d038e086c1d487c7092206820e3c1f500ba01a403380b11a46063402181150f8e02f629d81a08163019c02e806918c2010c1098011043609ac222867f0ef6355c058806700d201ac6a9802300260eac2d38d51046a207a058c06700ba01a46308011043609ac3ea408d831a0232021c05d038e084c008821b03ea19fc17b87370ac601a40338023002613f427b8d4f075a0ea4058859108023544021877b1aad010e033806900d6354c0ea8425050208d4156806700d201ac6a9823503aa010c07580bd00261afc37986ff0e9a0fdc0ff84551a46096415880a503020742156d07704420ee440d421b87aa1b2a10cc537093d05c631c863509ad033e2fc864d1fb5033601e838a80e307543d4405d895a07d407c801100d6019c0118013038e0ab439b80cf00ba01ec045803d01c201c434382f70922216c1d480b10432100429d88cf0f8e023c6b88d7d1ade1afc1b5869a80e307d400884ad0426071c06782ad00ba038404584250e6e019c3eb80cd09fa13cc24284631ae601c40da8170819b008c00983a91bb6)))) (q (q (q (ReplayFast.packedGroup 6 0x4a261fe858706e616aa91cc33f247135be00c802f1add2ef6590833317794a1e508821718594a1607c8130a5070b2413d527f885645120e5c0e3039549f6164827521fe0d8a93dc449157d49de2f48248a4eb01a40df810d1a4a05227ccc4ed1f3149c6150822ca4d710ec1e24c258c9a4a020bac52f08ee05d46128c29a0b61492612c52f232214841fc81751ff924ae612892b1851499647783faa4bf28ac2248a0aa4b319bc9088648a3b7476c6c3927d1e4d492e56a833316e9492657e8333173948fe338890ca4230b94908523986662972916c327027205828f6c46f2321476e8f691daa4230b9c018520b854608b245bc063116d47fe0738878a3fb17cc31351ed847608d46ca51e58c4609d28d1c67108e60b9c32449e793ce0cc419c89ca93cf279c4e65023827a058280ac1590331394e0a08314806b36f401a8e529f3f468c2814b5fa0462d7a7c8c4eb20293c4e7cf8f9106b23c4a8edcf5524fa36a25c2c2e906ed2b96572833906622b42572cb8515c91ffe05187fea3a31a440e08314a37f04140838648a33314e40d0515b8a76456a8cad04903314646297851ea2ff4584227917ea30b140c0b0518186662e328bfd1631651315e515821718ad45e606b8097102545a61998bd493e70ccc4f949e78666279a8b1c44915e94586576844b1651457e19c8be49feb14d43444fef812e0b1c13b43f19fea3fbc1f88ff8a2ab13945f24d5b9ab60f5476945f1848617c28a6c61d0d5517c61f185f0a2970dc41e3513d8afa17aa899c3e518153cce32b8ddc94ef3ccc53b512f8a9e46fa890d09f08a9447629f8574a23714048d951198aa21a62612c45b08c2309288ac4e31845441e80f8364a20b10a414580b88b1719b4324840d8b16103287cc6571b6b15f46da4a8b89c613a45454d479a8e17b26e5c6571b953f7633a8fdd1c41432686487809d4322cc85b856095b73a8456d409f813e02f26d8cea11b6143de30a85e0937b07ec4de50f589b6357a867c53b1d192a5e54b8b1e9e670ce47994a7794ee2b8a866c12709fe126a2f6c57d0bd929de19f8a768e1f1c3c12050bb8afe196c30085b5842e16d285bd029087e22ca851c14d033540be21b85609b0700bc23c4ae1a05e360c56e4a7594ea2b82817c33b205d425689d83ca8f832f4c2cc476f8eda1dbc3e0879b0cee18a42f6508f81aa0a7c845d1590ac21a6283ec6670d2941be2388d48a0bf10dc1fd4a6f88e219224dfc5ff1b010ac61588a6f056a26fa158c2b1055e27f282dc43707f1415e1c79012956b195c55a42e382d6066a170c2e305c2441c08d41dd828207727ebc45b1fad40fe00c802f0751400e0a08c3c9b6719342c291da94f329e46d94a6994d2400a812c33f1519408e2738b6ea02f0b6c32b82f8a02b13b45f3500394720cec56a4fbf9f6e2cac2738b069f6f13b42758afc9f3313ac5ae4c3d987a139c2768f98987b3edc2758c3c9f6f30842728c2e987b137461e4f9989c230927c9c3fb1f1f10dc21c8d809b3b367451b4f858cae19545564f5794760cec56b4f4395d615045744f33948e0cec5714f2981e20b4a788c4671a913c1e06185609df3068407781609ddf16240f84edd81aa030c1694ed9887e1a52768c11d20be0732429c64d10a53b061b983f895470cfc5514e918a723a4254bc33f152d3af623384f109313aae21e83c29d4f07941024ea1867e0ce4537450f82d6143a748c4ff1d213a662fc8fe49d2b0dcc1fe4cdd88ce3372258c4b10eca1db2052c051014929d619c8a749d23049c2504e8d8bea442a740c1fd03f626fa66ec4f119b936ce6d98ae49ccb19bc2c686489cc707f40fd89c68e9714e43a54e5f8c8618fc72f49bd83fa26f272fc2270ba939567ee86749c8f14ac2348499235a0dcc71bc059075538c63368648944b07dc51242bd8be60af2716c33f151d386e2f983fb07fa10e48c282bc9c2f17dc8c24e078afa43b44fb4ddda3fe40ea570cae1148935c61c98d7c90e721cc3c4492b88b230e248cc919125526d60fe81fb136924ae6b8892a92330ce41a0891892470d044914ddb8a7640fa6eac22b0ba937462738393090129e619c8a788ddf05bc37786db023536c66d88ada9b970b6c4034dc3872e46aa6dac1f91fbd35f66be875d090129e619f8a7894db0ce419f8a6c9b670cec5244db1867628fa6d7cad9067628f26d2ca39068624ba6d1c019213136861a189269b3b0cec5694d978f161ef26c9c57b0ca63f7a6c8c2db0cb61aa26c4c65315693616550833f1679360e19f8a7095c30cec5704d818cbe1a4a48cc33f123124ae489833b125535f63c3903a9af3194c33b4d778bfe189a056c05301591c6e1bf871a9aeb137c2748c3a857b00bc00d82bc9ae30cf46b84d73867e2472534c339067e29a2491c33f124529d619f8a749ae30d0c51a42bd87020dcc15e4d6f875216aa6b6c053014d35ae19c89349acf0d0456d4d65925a0cf45694d63863e0d7a6b0c66b0d2d357e1cb90109ab30de421a83f89aa73eec1e68fb69aa3137c4ca4d4f88b6008a6a5c7eb0fdf0d0419987ee8fd71fac19b88449a9319a43244bcf8182030c5e749ad8cda17524b9c9731359351e3cc8785207535161998b9a97070ccc5c14d3f86622b1269ec45b0146348a69dc331159534e65638d3786622b6a69ac333174934ce19c833316f5) (ReplayFast.packedGroup 6 0x4fc26686570cee1ef439682fb06c6193c3268aff13a218d42ae869525964d0417e42fb8c9e192c5838657068a0bec16f8ac0841f083c325864f1a690bf6326843f2596081c2b48cca841f0b6c26c811518fe05841e0812d0cae19dc3e287bd0d5a1cb417e82fb068a0bc40b481610d0a18d4327863906820cfc10784cd23aa428c4c3420f8c9605a4178832706c6083c0b0801d00d207043c988890c9e461c4dc8217151d2226326864b0bbd1e4e15386370c6a193c2ea85ff087e0a64311861f21ba2642358c069025a18dc31a864b0c9e18e44618c2f18422bf409f8141099a0c9c5ae82db0cae222417e82fb041e4a1c1a289ad06c610fc3c943c1a686136408a8c7f02c201a409681690c9a192c32783b318464d1c09f8141064e00744268c2f18562bf45ae865705b61ac41e0888905f60d141b18793a5964092358cc2d250e15ec2db82fd0d621e4a9a3c64f109a3082611c4d9022a31fc0b081690d0a193432781c10996308c9a391d50292428c3a289871996060c65e53478c9e2be48afc31f22bd31fe63f84d9022a1a1415981a10aee3346325864f1f7e045c27384eb134d31fe26c864d0c6a192c31c934718464d24669815109a60acc2f185cb199a31fc8a983d919ad31fe63f81f30c9e1a0c668827b04c208d44dc5349a6864d1c2b4933e984719343278a0d184607ec57c5347a6924d1c6718151195603e496986e10db20acc640803d031a04729a3c64d268d4d263268ccb268f081c026820b03c24d163418fe9056609da9a1c4d926694d060fc8a38a67f19343278c2b142207ec57e533da5960d8a4d4c40f075d2636326864b131a26a299dc33917dd4ce62ae9134a66f193432790c6934304fc0b0498d8c9a193c4c684e91341437634290dca66b1a142bb53338cde0c722dac65b0b694cc604b827aa65f0a9c3cd532d8c9e44fa995c4bb1ff54ca61509236a35746ac8cb53278c9217548229326a21b0064886532785420c2c11553258bf609ea991c537073e126291fd23f00614c86334855f0d2d0be610b82f8a63f017c03080651ab94c7602f80e504fe02e28b7c1df22dd4c6e1a5835ca633119c98bc6710282134a47dc64f11f53b4607c81a71da14c56294853502f14aae02492aaa627297c51981fb13654c460a6919ea337119c8cd50c988b615f41cb859307ca4322987d21d09d63952985c05909313b9623092329c234c2c7728e10a61b1a140cd530b831a3842706c18d03063832744c1df062247c273dc619087e1a5a73bc29f04ad389e95f86969c2b38540c481831c4d385670a818d1dd139a67348df29c47388c6f34e739bee39dc0c28e889ce339c40c28e829cd33a140c28e729c4739a40c28e7a9c23388c0c18e109dcb06247725309945a27740fe89c69d9307dc0fc8b32949f3b2455981f7149d3b260fd81f914613b1e0268ea69d6300e47584d579d92355c1eb8ec6a60f00a41d55305863e0ca2981c0ff02614506298914084a307bc128530183ce437a97fc54501ee14140bc52fd8ce6179a759c5bf0c913ac611d80749a9b353475983d71d614bee00b92fa94cb0ccc532471583ae096c38a52fb805a0eaa5c2c02f005a2e12844c0eb2111268e3a2814892172514485821713454be60f3829b04554bde079829505a94bd621a837907954bce05892170b554bc62fb8274a5df0a8c11852ed8a9e15d2975c6430a4214941c0905aa5d314bc88552d588e6134a3cdc57d0f0e1e6c96a85949c83016c72052e78aae47b2972d045045d2016043808304e62012971c5cb21e54b8639b83cb212a00bc184822ea5bf0fdc8b587a6888f14ac22352dd89fe3faa2dcc2170b71119607c84650965462e29c918a85f30b7c17c509789d2425a96dc46f0aae135a96cc6450c7a0c6296bcd950b6236e28e2c7830f2e471496ac5ed03e6090c13a51a9a3521efa962c5fb03b616aa93fc5d12415023601e808ca33b14fc93f515b8146456a866c5392199206e2fc919c8ad70ce440d40df81be15aa3e3c0dd0f8d3cb62948f2ca36b14ac8da52538a62494a39cc66506464b12352c0610d4910660308738882f10643438416a5a7069c94247098e121ae4968c075000a0882967c07d023d4b360269032a5970b1c16080d6a57714a495d52c98cbe1a4c15288b2a58f1e0c2cc46178cce185c34a52c58a021a02961c05907514b062a98572a31b18448c643f387e6147a95fc34f069a035a95ec4fd0ae14aee2a68572a57309ec13c82c104ad239604b88e4a56f015402c8198883b020c044841ca56b46c420a52b3828a134c958d26b09a14abe0a28318a47f484491f52ad82720c62955c0ef01513e6600e81668feb00f40d487f496bf3e645af52a988d211b482452a78b1235ba79ec471070500d68a98dbd1e7a00d411b8f6294df19c4537529595fa42bc58b515584f209ec16182569ef70cc45194f2f89d64552796c54b237139267f38160921b07dc4f6466d8cda24326b7c5f31add38ee7bd8e3b1e59390604492949c6738cc7c08e4904be3cd2719ce3304b609847204e339c6609747974b7786662dda952c0bb018e0b3a951c33906620cec51952a18526094a91ec46f24794a6e15e83f8a533035494c506981a241a294cc0c3059d1f5e02087d6a52f06ec8245177805645da899cc392266310a94ac37300614a4627684eb1739)) (q (ReplayFast.packedGroup 6 0x193c00f86e7032606041788c9919663314687821b8ad2086a64cc55503ae110c037864b05921fdc0b0864f003e1b9c0c9832705e209641ef8cb9199226864d09078991b0bc40a683071926326464e8c9701c60a2443c479f8592192c3fb832705e2110c134855500de1a1408a8161060e1e7c66d8d0119ee038c143887898a701fc66849a98aa244d24d0c6e1211a091a3fbc44307b634241ea8e1f1a151e7e03487418aee0bea381c1a70265110e325864d0bc6188c2fb855503e609e4164825901ce0f6c1ef83d50e06110c325864d0bc6193c86287410b964be468e8d131a160bc41d3830702b6100465b8ca125be33623a0c64b19e233dc193815b02aa0bc464b8cad22da3332221c3d507be0f6c326864f04b21acc35a87730d821e7c2008449088610141d38d151a2e344c21a84d51ff601b499581390a0a128c68c81a30a891c0e2d68c8d1912172c6418237218a1c0c936471382ee1482373c0510255088e02a864d0c9e088a2aac64d0c9617dc1ed86230bc61b9c1378ce51c3e1552373c05f0d0a193432782590dce339467683a707be0f54200841b19d2339c99585cb218e33ac670828f190200cc22281ab19951b9e342825904ce387420f8cfd1a360f541458d131c26172c6ac86bf19e6345438981d924ed18be02c812a84470dcc4d441398c9a0b2c2fb90d921b6020c90d4137802e00b41d6401f8dce0f7c09b801f02b6268209bc6e7026e0f6c6844137805a005c317401f858600ac00f863b0c7204dc08981bb0c6a0b2432586e700de057c193831d045a06f43fb86850c9e15cc2e58f9e803f1fdc373864d0e8a00ac161801f02720554084822b19a64c346618ce3193633c40c1823705da240200fc64d0e8a1b9c0168017003e193432783ad07b6339200fc63b0c72044c16480f70c9a1b9c161801f004a4364073802d002e00ac32783ad0c9a192c31185e318a6088c35990c507b60f5467985cb1a25088e325864d0bc616b421086350dbe1d041118d111baa10ec89a4dd58b5a18dc31a861b1baa0bc409780b30c15344668d8cf907a2172c68f4223a0ee1b7c11b914f044649b443d82f11a22473c6814c5387b632d23fbc7f713431b9c01680170c9a193c1d683db1a2d206632588188fef1b9c037801f004a18d431c84d918a6268409d87f721b1314e37382c909b21a142bb806f18a5399e6718c9b18e30bec0344c5389b219343a2864b18e20bec9168ce28dcf005c1658fe70dcd0bee325864f05f6314c26d84e3160d314e17d864b1cce4cfa17dc64d0c960bec99f84df18a607ec51542fb8c9a192c32784db09c60bea638c64d00d204fc64a8c930ad20bf2373c2c9002e39a409c8c6105e219343a28c6701ee00b4325864f18ca0eb42f18623034e04bc63885ad18f21b9c1e6905918e6172c634828f03aa0892734c64b064e31b2733c4df1655395690c921704f138ae8b581329c3f015499b4e1d8d0a193432783a700b6106c70cc3730759384e20f8c871a2635643cf84051a29341614591f493ff043c0bb49cd939a26d44ff46eb86460c520b7c0ff0d861afc36286e30dd61be483c90cb02dd217600c802f0759212e1988333109521662fb885c909f031c05d8083010e0b5413b448388b2137c241441d8bf210723f6c8590fda213c43683e51a0912b62568e729a0b022404180851c563414776818d1c3134160448083010a38ac73a441d8a6e0e7c20e4cd78106021c8914cd185121a9263fce131ccd30be70e8edf031239e2616c0c9018a48bc27d84f10ac1308e2fc8e7c9843062470f47b38f6639a25fac18503992d7624a83ac955711bc2934a99a362106a547c02f005a0ba20edc537073e076c40d4a259caa40ea4e8c5fd1fc926b609391ca932317ec8d348d98bf60e9446c48c384f203c405348898aae434a107c64d041d213634290e48ff70e5c81d47f789a210ec26947938c9a192c2f346b18f921fca23fc0f9036a04c21e0c027010e005404187fb0fe504fe325864f027e2be2111c1d5046e088a17dcc3103f6285209fc81d161504664eb8b2303f228fa034c4d90d0a15dc034411780b644441d640698c9601a43278fbe80d304fc23f84d9022a31fc0b081690d0a1934325864f022e046417d832706ae0f040d0930d23aa4cd403486b1239602743c984cb0fee0dc41d747f78c9a339468c8cd718e209bc10581ab1a0a077c849823919e51e4e3c98c7107ae344a3c9c64d0c9e0e9a358c64d0c9e081c6338ce500aa431c2aac3d519cd01a626c8161261a47540dc81090d0a068400e864b02d20c9c034864d0c6e18d431c86b106c61e4c3fb84cd0aaa407c86e90d7053226b42ef45558aaa41223fbc4cb0fed1e4e34286350c724b2c82485550a3e10d426646b183e647540dc864b064e01a426c86350c720d6c35884cd0fee47ec3c947f78c9a213437247938d0623948f982748dcb3a045128a988d63475408487f6878304fc26c933519a10bee08a84d918fe05a418f8161028204fc32582fb09d20ce45fa42fb822a136463f8169063e05840a082fa85fb1b9450c42fb8d0a13642bb933a841f09bc103413f89b2045463f816102d204fc10782fb0c9e0ccc5a242fb8c9e05048af420f8c9e2be40a08aaa827f136408a8c7f02d205849a183c10d6201a409686350c96193c31c82f1064e00741078af9160e) (ReplayFast.packedGroup 6 0x1b40e1843b23e6036414e8c7b179e37ac07990b31a4237941858de710f20bc48958dec86174be490c866f0616173c3244bcf8876070c8f98c831bea14745e74c838876070c8f9829d190637dc25d83c3005e095a641c0610d3a060445a4c7d8b9647641e24c79802a02ec7f34c7780ce03cc06b4c7387b637c2141c1a905061dfa144c07f05121b3a638c1551bd931be11b8ded060e379a634c37723bd318e13e827f05020a146f48de7260237ea62fc1531bed314e1ad8dec96bf0c1c6f64a539b463f9a124c28b049247dc30349a7a5f2268e1818dec93430da48a88df0856f01fc15b498d9bd220668e78de090130f5469087c79bda05741e98df68f4f37dc3d1c15d1bd91e7e14080630f9a1c7c0e981d904b2093c6f44741a1aa377a395cde1034a378a156cde3034a06ac0d48de11bf237bc8ea84cb05591c3e3488dfa8d8f038c6f145c1852210a41e183c50946132c26185ad1bf237dc0db860b0fca1dd43d145bb82a237b2264c5c10b75110e2fd87688677025c0d042fd8936462c8db42fba31a189a134c3cd07aa3732111c069066a0cec55e421b9c221caa0ebc4c1097219220c9c4c50992411209fcce5080e320209cc33314a903fe07f825f04b6380a07fcdff04ba3ae2035c67109a101a619c833f0666294a024c02f03d635bc1d7401f8436007c6328049003e01a40ae8c93131a336a034c01f19a5012600f815719a5007e10d82cb0592007c1788e690aaa0b24325801f05e20c9c64d8259009232143e386c50df2063410d8e690d0a19340358cb102a620642bb80691cce422425181a3134501ae3e386c50df21b0c371818d007a192c32781a725a6202484484a30ac6140c40c40498592007c178821b0885007e10d82c904b2088c03582fb009239a463080eb034e007c0af8c5f060645b407c87a718de3174370826904de42346358c6703ae314c1238421084e318c09c81bd18ed007e164821b00920bec6308e69027e088c035801f0c6a18ec16582c30bee056c18b81930b96395411680ff005e10841e241938c6a18ec17d82c904360124734813f02b60c5c630822300d6007c16585f718e6109407f8e55044e064c02b91668327088c2fb86c681ff069c075864f010609a4373819318d60604631807f01fe41e435286e305161bdc63c81cd1fee159c63b404984460bf416585f71fce0124363d09b04f10bf6026869e85f704fc10d81530e1d04fe3428577027e0bec686864b0c9e400c5af42fb827e0bec0b1804b05963f9a17dc6c702cd04fe111821b003e1a1432686350c9618e416485f7064e0c1c181874118c231d40b08c6f22de319c3cf8e550aee172c17d856909a60bf409f479f8c9e096413486e718d6064c0eb89a118c51d060ab82230592192c19383070e82323c0d38ca500d618d431c879f09461344269813308761b8c09c86f7037a42246488185056631ea3a0c1570c960b241118327060e09644c682b30e81263603484a30f3f1a14325864f0aee30f234fc64d21cd088e10d8259044631a4678815702a2325c656916d0566320a111c21b04461a7c363870f82aa31b2363c2c9043639a40a0864b0c9e31d499a8c3c8d3f088c0a581511936088c164814b02a64cd40a8821b0586343434282a704b231c4671909d04ce06846428cfb01ba06343e3803d0d8e2634361870720aa1c3c71042238446086c342864b0c9e096434f879f18c2317403d80dd22da317c0ad8c750aee188c63c828f0852234c2518c3c8f3f088c34f815702ba1e7a3fbc01b07891e7e12c87410d0a0684325864f0aee15a43cf8c7d191e0634034898b09be269a3cfc6850aee018c12c81a70f3e31ec31191531fd2329c64f8033051e101c222479f85960964638916d00f232023a0cc8b197245b4652469f843618d431d82cb0592096418c8e69190a32c48b68c9b0aab012c7f3422384de09a410d869f04461554633469f843618d431d82c90632110e1598e688447088c13486230d3e086c2aa868518c231ac221807f01d610a40ad88d30e8231d22aac0492689110e6308c6b18be069c03f80eb08520d9e07c86a48447188c10d82b318f1086e00f864b0592155422182690fee0c9c178821b06060c1411180e30c460d9c43c869f850e0a3c681436781c6017c6778cad06ce33e403f81a7200a44121b3c64f195a1e9c83c8c97197e064c37342238fee0b24325832704360c0c178844304d215546678ccd050e47fa10dc7f70c960b2410d8155044632a40ad8c9301f233540d9879f064e0bc431180e719be10a462942238fee086c0aa844304460f6c1ea8cb51c3e32da111c0e30aaa1e7c0eb87f70436056c2218259034e0d9c64e828900fe017c3118ca708521b34846824907b617a464f822319450d9e2aa879f03ae01fc31d86350592192c3fb83270436055418e806b05e2110c041803900be007c32680f90f4e1b8434f83670bc6089c2e5803100aa0f6c1ea8d128f3f18ec31a82c90c961fdc193821b02aa0c7422182690c9a178c2e583d519fd086e164864b0fee0c9c178844304d21554037801f0c9e1e7c64681610dce06040c98c99198232bc680821b199d3266221806f0c960b243fb855504d20c9c3cf8c8d02c2193c00f86e703260bc412c81d71932335465489a119753266221806f0c960b243fb855504d20c9c3cf8c8d02c2))) (q (q (ReplayFast.packedGroup 6 0x174e214806300421cac12381091bc201f4086810b0df600b436986a720b2174c6f78de30c3a1eda2e9c0d5053a37a40ec80130ba637ca395c1090e55174e63d84cb1ffe0f2a123c247021a042c0168c7b10121f0c6f94247848e0fbe4048df2848f20042e98de70a92327c6f484210186091c6f780630212378403e86fb087610d421e8df91bea37ec0d885070daa1d1c1f789a11a4208e46f691291bd5200664f8de90212378408686f11be610ec21a843d1bf2149c6fa8dfb0a0e17a451046f187aa0f4c62f8d20848f1bc4086810b18f6132401686f10a9204246f0807d0df606bc2e98de700c63264369871901ee00ac12b8de903b220041a1824699470ffc1fc852d0a4132666518df9085e10ac6f98df5055b0ab464c4ca38e2e10946f9471789963262378c5491bf61c5c09d85d31bce00b437885b1078e37ca5afc10b021210cc218842d1bf237cc6fa900d25e91c5e6fd85ad0de304246f081af0ba6379c03186fb0056095c6f481d9065a1bc41238ded04b205446908429056e08dc8bb8de48de301f437d80f70e2e423437886cd02e610c421685051be6402c6fa45d396be328a2e7c5cf0ba61922651c02b04551bee651827d005608ac6518ca71bf60a4437d4ca7994609f401590de994b31ec2644ca39bce0a1c6f4827d193f00ac12b42ad8872483a0f5c1b7055a0c146f741d7993e31ec0f481eb03ae37dc0178019078a030c1ef8ca19fce348264fc02f078d17460d38de285130b9472f8e64800f06cc35b80610a920a246f486b3000e1dfc1468de70b8a4862058cc7b07b637c41bb83d507be37cc6fb80b10b96075c1e3412f836601842a48001000600e40978de50dc6485c1ea8df30ba237ec34ec42905221b3a0d4cdef0352378a08fc4a500c602040d584270ad2152400582810d3a1b5408f907b03021de497f8de0990b128c28285448f4f1e9c1e98df28c1b17a43064c6f890a4c9a4d3c28b24ed177e2d689a71bce0a543bd82d505a639542fd85df064237b24d3c5ad0b6237ec21f87bb85321862099c133098b0dc46f887a303270f646fb4133a4d604cc2e58de6826710ec1e184cb1bbe1314251926b001631ec09985490b861f0c6fd828f259e47bc6f0413388520e2c6fd400b8016348405f8ded02ba37dc8a883d91be1002e2a481331be6002c6f380d307be0f6c6fb8df121e645cc3b885ad0b86128c2618df91bf6377c0c9828f19224b3c6f781bb1bc1050e214842302851cee25183c28e1f130c6ef454981d6378a099c13319090de62b38548832710bc0c98df2861f05746fb4193886610ac0a1cdfb1bea0de41c540cb83de095a010c0e91bc5003e0728eb0801700840058d2116be003a005c0cb0042378c071805f038237e40df8def0016068c03a86b702864be46f484270511050e5af80208197008406880cb018a31ec01c803b1bca37c40ef822d045619bc187814318d100860c980208df7268c6f7460b8b9608b2010cddf0042378a0c9c7a303250086690800b01c6182c6fd8ca103be079c6f28de9007201d435986bb0dbe1a9c0108def0df61eea010c1a3037600848f581308c173484214860b0072327c6f2460b80161c3c07181a30c1601d400390628c17017c00581a301c61c3c83f90531bc20a440dd8dee8327003c63d816306020c240c9913b18f9003e068822b017e438a005c00f00150eee0de8696801f003c2e581939be604ce05f9151079a37c2007c0bf01a2475a005c0d11a42002c90982311bca31bc6ef8ded0606003a005cd2100be068c05f80d10b5a17142e585c91bf637cc218800b1bbe06fc0dc8def1bc2378c148807d01c60f4436686d31be242343bb860b0c3604cc11592f903a637a41238259055e0b4c6f541338196031463d822718de0c3c0a18c691bc9002e2e28dfb0b9637cc2188d210266002c6fc81c3001d04ce69080bf01a208ac0ef8de5047637ac6f6813305aa176c19341339a4237b411d8deb06b6003e0c98de2801737cc2558dfb0b5a068c17881330dd21cec1dd80730016003c35282910516269c6f74ca181a2437a3ddcca11bd51c3e17892f91bd20a2c03f80d10456077c6f28019046202fc7f38d210f7610c438741939a4203440c982f111a708c42e5841987aa37ca0c9cd2101c637bc06980d118f6327c6f2823b1bd637b46508dfb052210646f985cb045a48649708de90946064c03f8df90866234a650c0d301a2188c2e286188833068c1488431083212ac6fc81bd1bc247ac03e86a488331064469807f001637a41dd85ad2431327e69080d103be499c6f983d123c637c264ed2f900fe37a264dc7cd11571dfc00288aa8e1f172c6f940218b8a079c6f481df1bca128c0178027004232646f984ab1bf23fdc38780f4993310f41e54c97851637ec13f8deb0b8a1c3a649c1bf0291269e4d38de88b83077c8f0436988460da41f5429b9bf6187421480ed0b5a09f406a84a30b82377c03081b31922379c14d8de9242a1ddc3054c918366018417a8c8f0d9e04d4383800d0449323e003800920cd17061df85c0991b0f7c6904c838846109421384291bea37cc6fc8dfb06f2132c755470f81b203cc6908de30e1e379c0608c8d1be6320c1164c8d81e632161ea8d20990700bc06183c48e1f01fc0d38287046e1eec22f8427085237bc3878df8979f06ac6f1430b890a) (ReplayFast.packedGroup 6 0x47c690806d1bbe06d409a406d901237cc08f8d2109860432010c11f1a4231cc4048df306e207646f48087101237cc03680b5001600841e291f301ae0f0c6f7829f053500864048df3086a37d40408021078e16b40eb4021894602d40d48de70502008408f8d2100be07544048df3086a37d404086d50ef208e421e8dfb0c3a1c7c12c843b1bf203540ec8de918f61f946fb84b9098209420ecc1d5101237cc05a81a91bce0a0408f8d210472008402f82b7242a16b43bb83db1be20dc48d892691bea37ec2f4861d0c11075e0ea80b50352379c140811f1a4208e4010805f193507562138df9016a06a46f382810042047c69082391906092c6f788091be601b421484231bf637d40448ff68353047c69084190352035408f8d2125c631ca0d4c3ef0b960ab205ac11f1a4237ac1f780b51bce172c15240b59bd60fbc036800b03d602d421484231bf637d414c808901ad02d605a81eb03aa37a4143807f023e34846f685491bd60fbc03681d700be002c36787070d960bc40d48dfb053242e419480d6835337ac0eb81d51bd20a1c2a4811f1a42017c05a807f0d9e1c1c36582f10daa1de40f58ded07de01b4009800b035237d404480d7052e37bc17a8ddf0292055425184cb1bee1f946fc41a99bd6075c0ea8de9050e152408f8d2100be02d403f86d50e66183205ac1eb03aa37a40ec8ded1bd60fbc03681d7001602d40d4829706b6035c85c82d5059e02246fd861b04b237d42f4824883d707546f481d9050e047c6908ded0a9237ac1f781d700be0354210843b086a10f46fc8df51bf60a4c0f581b51bbd0a4e2f4807f0daa1b4c39987190c0e269c30d825905a5075608f8d2103aa08dc6f282091bd507562a48deb07de01b40eb800b1bda0b1486d8293084210ec21a843d1bca37e46fa8dfb03aa0204936828f20b20c1c3e642c59bda15246f583ef00da075c08f8d2100be002c6f4807f050e21ec383905906020b1406b842108761b4c6fc830783d642fc6ef42c59bd2022441182c51be90c066f4807f0a92047c690805f05320a5c6fd8def03521a72162c5c31bf617a441242939bd6047c6908209841231ca117d2f9209e09e20ebc22f217237ec0eb8de70b6237cc2d691b11bea10b4040806d051e047c690805f00161524162829321b60b3c21d82671bf2379411b8039179e414a162c549045e42e46fd81d71bce16c46f985ad236237d42168081051e047c6908de903b20f6c6f8837121e60f1c93592991bf209644d383df0e3237dc85f870e845f075c6f385ad0602186c31182c5059237ec14785b11be615240058429023e348402f822f236210ec6fa8df90102314c6f781b70daa1ccc68292a11bd10c062d6830121de0b4c14b90290bc90c0616085ad0bca0c046f985df18a622ca180c5ad0bca002c117843b137e10f46fd422f80da035c01483c483af16b408f82a51a41064e822822c82673f9c8ec87f6823f047c6fd87c71be613141c5411f8f4e10a42ff81931bd6318c2a48de30b76377c0d38ded03ae379c08f807f010201f46f48df51bc23fec8d884a30b5a32446f7830b2485047e0998549085216ec6ef8061032637ac6318de3034e1b543bc8ded03ae379c30e85670d56100408f8df51ff6321426a411f832637ac2dd8ddf1bc6047c18741d798f6172c63e91d90e6e075c1be83c914de08ba0c9cded22a637c40ae8192826704cc6fc42ad83ae182a152c77b054737b418483010161092e6ef81b30e81091e1b8838a80e30a54038417383564832009c01307dd01c64d1822a8027004c6ef85d10026377c03882a31bce37b417a8def0496348412381730b5a0bc437d800b054a0ab48958dea855b004c6ef824b1a4205cc2d686fb01ee00b40108239055a10f438490050e7604c2156c6fb0042091c0b985ad0496348411c82b71bd2004c6ef807105ea37bc17883070f3e0ab403e835710310c1e30e8dfa855b00843cf82bf00121f2c39142a5852e0a746f58de9004208e415b42a38b9605ca125c013005a005c0998fe701860f0c80384730f461342123c1730852170c6fd4173805a0f140098ddf0df603dc210843b086a37e46fa81b50102152483d802d09460f1a038c071087637e40098ddf084206d42a480f70df610d46fa80810d4901c601683c300e237e425d8df70266323209acdf9097604361ef8df680e3152401683c50b5a0f0c23984a30026377c37d80f718f606d4213813500fa323c6f08de7021e173a009c6fb01ee00b40848de100fa091c39580131bf60a64152829f054637ac6f78de91bce0084196806300e21bc46f987171bf20ab46fa87dd085641c2038c0131bf604340858ca480271cac12381091bc201f4086810b0df631ec0098deb052a01c40b9824b1ffe37ca125cde700c610c42a486cc82e701c412380131bd60a546f3806302123784395807d0df62d7c36685bb0d8e3482038c1091bc2091c0098deb052e37bc1498de9065a0a546f381d90e56035437d80f7005a4234376824b02e617a428283ff1be9004e0098de70056042c0868c7b1bda0c1c11785c91d65004e12380c1002e004c11c8ca080270084395824701aa04246f0807d005a174c6fc8433002634844048df3223e0084060807100f23792009c72b00c604246f0807d0df61b4c82c87471be622ac0094747848e0354016813b0785)) (q (ReplayFast.packedGroup 6 0x2c0c4548b2f0c9a3f9440b46078b2a193c29b89d10c0d1ae60c58b2709da12ce3ce8b3c88cb116432a84e90cf2425c3df87bd0eb21d8424190110966119402281a7023603ac36d90fa8d4f062c2708b26844f2cec0c5844f164d07c611381f08d3b118481c418b8d4e1a740c58b3d223620d22dcc65d077216e2353c18b0cbe2cf2351c65f22351a760c591c7167911763c1845c8b7713f48c5418b902e16ec29f854d163a153c58884610caa165433b87bf0ed6142c0b5818b160614c42a8855310d221b485292cb06c6067404b92be831716ec2a68b1d0a9e2c4423086550a7e137c33c87bf0eb21dac816850b031624ec29a845b205a142c171c11505c518367fd86d08c1719848d945bb8b762cec2b9853308962bca303c93b06861a242fe8a448bd315ec2da45df8cfe4a722e9c4f7099d16ee40b85bb1e75173e29892bc8b932c0c81888168b7717242dd862710d221b42a98551203e174a2ddc5df0aee13642e78b3d0a7e15342a7860f163a2c4459a84610b761ef43b090388bbf173c59e853f0a6214cc2948b0315e62c742a78b1109be16ec3df87590ed640442018fcc8ba7436453a45d1a622134a2e7c54f0bb62c442e784fb1606116426c853f166a40e43b187590bba20ec59743f181360fc22e7c5cf0bba2cba2e7cb110b9e2bcc29985768b9f176c59a83b90af6196439487810f1616dc4ec82170e722ada2e4c5f70b2916ee2a787e1162116568558a44863701ec02f80db063515260fb81f91661132e08582e8898b14dc24c426780b22d7207fc26701fe380222fc54b0ae910d62c28e3088632a3c89d442d8642106218bc31706320a840c9441986960d821f7c57b03510df632f87aa865b119c8cf849900b20eac1b8814d09a50c3e1998a6686170b7c3da43098666295a183c323243d0c062718fdc858b138c3f042b7840e082c2fb90bc855b0ccc4f842a5a2d22cfa151c1a703990a7e0d3909285374afc990918c85271714977428d8cce1544143c6150d2505f60bb817d037a147a125ce051da90926124824b140d099e04580ff1d6e0984761425d8116097471d4251a2760f0a127c2a1224d092e1c78a0284930e4c501422b883e14b41ff8416844b199c34b4221a1c21a5a10fc0e906b20cb438a4209833a01440cd41eb820e34920f4c5f711f5079e02880a683b344ec1e341d789c61c720eac7830e4e48a42ca41cb8a6e3a320d4c3970b25050e1d08218825f17f413d411f869644b2086c1bd205d02de31f8647062d02ce164835e8163119c99140af89e6467a038c5fb0b5501b65e2803388962e32010c4df1abd004e6ee800b870a1ec2004c6350d11001e19a8ac6800b17f43ff400381e2014c0548fe52101000600082f1000a000c6f34001823e008407a80051bce00040368ddf0042001c6f780091bd2325c6f281df00e100260038def000a379c004806d1bbe047c690802101b2004c00581e7015e378483f8033007237941338204800f00840028de7001201b46ef811f1a42000405b80b301b20a440978dfb00ea1acc00386a2815f481c12790490a5e0cea002cded00da377c08f8d21004203640028de5007200041468def050237ac1ad80090026002c00682f120fe3784903803ba4de4122006c3270cfe0582002c001051a37bc1408deb06b60a1c6f4828f000a37ea004c001023e34840d48de705020a3c1468287046e37ac6fd8def1bd237946f6835b000b188c13382d08003000421281431be5000600480011bce268c001c0210182047c4698d20800300340368ddf0042036408f8d21000637ac01d835700021ae435d86f90d4e378c15c81a70686072a000c00d0042036408f8d2100ea02bc000800480770034004803b000a02be03685d11bbd00160018deb001a01b46ef802101b2030c08f8d2100be1b3c82988b70e0e00142518221077216b41e48df2807701b46ef802101b2047c690807f00fa02bc6f48de10fc61c2a001c00d001201b46ef802101b2047c6908de3034e1c2c6f682f106b6000c03f807d1319000e0368ddf0042378c0d380d90186047c690805f20a6000c01d907b016237c2006c11f1a4208dc0068de48163128c1ea91731be5003601080c3023e34841ed8df107be0f542d3805b1bee37cc86384f322e500260368ddf00420364061811f1a42017c6f781b3001237ac0588de705ea21e40068de4816300246f5810d023e3484152909903d217240584009821a047c6908009047608e40eb8de503be379a004c02101b2047c690806d1bbe37bc0d9800908be379a004c10d023e348400480391bca077c0108135818208aa004c06d1bbe37bc0d9811f1a42017c01080d920a604346f7806d1bbe0084060807f000200246f481351bca07840eb81d50d6641dc0ec87311bcd076617a821e83af0084060811f1a4208e41158de683ab008406c811f00ea348209ac10d00da377c6f7811f1a4208ec09a8de705ea203a09acc9d021b04346f3811f004203d408f82a31a410436178806d1bbe37bc0d9802101b2030c08f8d2100be117c43c82391bca37ac006c10d0d9e1a94383800d07b608946f883d50b5a43cc6f9410d823e348403f82091bd101b6638806c816b138c2748be480db047c0868d20804320246f9802100da10ec5e78df880db01b44048df3023e34841ed91731be101b601088091be6) (ReplayFast.packedGroup 6 0x143a58ec5fd014609e2588c6ad265e187a581c3e507612bce0088361069e4b2c1b24ab78666062a546c0ed20d92a2e0158d82919f370c4674a758aae1342537c39909890a7e01c829e94cf3bf42b38f3e94a743fc8c34a458a7a1a2250cc52b2349281e2fd932c931b028c09748fd8eba15ec73545b19e7216c47a0480788b2201a3fac23b1b3d1bfe14e87cc8dcb11242278b94822304440cd46a58a72128234fc35326410a6e14d92bf22b117065458a9109be2a3213fc4f70ae9046637281188307060c63f425b88c6421429986d0830730bc0c681831c1506ce294853108f104d612d8e2e826704cc0268fe7026a03042e292128123024422a413583660f4c02681b30566170409a83d91cb104d602681b314a6170409a83d91da509b62fa8626826b06cc02685c1026a0f6478c4135809a0acc0ef81351fce170413682f101b2263413f8ead02ae3eb213fc2b3009a3f9c06c81df026a0bc413685c1131a06cc0d3806100f610a43bf86bf04fe0f64751427f809a17040ab86ff04b2451c7d041b38fea06cc0ab81591f5106ce3fa82b3036639740ae8e4e83671fd413f826d009a3f9c060921303be04d42df866f05e2036434f807b11fa3a1479280f908521a940d681b3036a3bac78b8c6f1e4523f63fa827f00c2013415981df026a3f9c2e0826d05e203640d3898d1d5a3a8c2148407008223f43e7498d834e01ec07c92df0d4a10a450347f5809a17041e687f50566396c0ae8e4c8feb077c02681351fce0364060921304da09fc21285bf0cde0bc434f807b079a1fd40ac815d131a3a0c07c86a5035a06cc0da8ee91e2a31bc78e498d884a069c35280f91d391fd621282f11e36069c35280f91d4a055c7d2427f84fe01340ef87f50416169c0ae8a53079a3b323faca53009a077c10585a7079a3b5a13fc8fd04fe3b6c0ae8ece84ff43f41598e89029605440a98f131d5239747dd8f21031a1fd2136d0fd04fe286437f826d131909fe13f86fe931b0acc4c6427fa136096402681df026a0bc487e82b307a609fc5228a6702a2054c7d9427f84fe0a2c1428f051c723e048b681591d2509fe537827f1f16390c784815922da3a5a537cf9d1c963c340ac916d1d35299e87e8a451d8a09fc7654a53809a3f9c060921303be04d43378e890d29291687e829105160a147618e891ef9286650c8f9b05163dfa50cc27f050a3e1a503cfc3080e3982501c72103be482c938926093b3316c61f8c4d1dca305a048d09f012126fe03f807b010238fa4d3cfd1093d268e537923e9343069424e43018caa0c024c6d09b04ed2586324895d88ee11d4018424b9c0a092c2038e089277137c2748a18922f109421484231f8d23f612c86fe8e7b0134105432d8bb60cb22cbc6210c5e16aa1f0c57b0eba1e1c39e87910b2e0f8411b85b690670c8c332883291df10448b848d380a6082a3f2cd6506721f92460c337066624fa45bc43907f104ce63e85cb005e04cc060822c8efb1df47f94135826a3f9a455c341067e245a43dc95f066a2492436c86d033121e60cc81a10a5e4a5a436d26f02fd1b3e03f827f0d9d21a603f807b1c79036e07180db1c51010e20d8043082920d62bd8728904b0d4430b482384a217522e8d3230c86206a196c5dd0cc6119c2788ebd0ba2411c988832d07324ac240cc66906e21f1c1e240af88ce02bc2798737034a0dc424c480f802a4c1a406c57f0b692026016801b02551df6935877c9003119c8dd47ff8c8a0c5a3fbc9ff203605da3f2c34112c11a6e23785570d3619a48ae84d08fc703e410a45d18cc6174482347e188de155c34d86690d2e35240dd89fe8fbb39fc25f915d23711f36320863b0c8e032a3e5c8c106660d044ae47c78aba47ea085c10b192505f60be85248f4f1e9c3dbcac3066e24c23d3c341066625423d1c333172d1e7e32791028ecf195423085410ecd12c623084b11dc91d8e227844b181906960918129006103760d280dc8e8f01fc98e4175805605d238bc0d10e2d0da6201836883b318dc0ec474181e6294a111c25904451cee16492f08e6f13cc98c47338bee4a0a398c52b231d06e6334933882ff06e40bf406780ce4b32395c5f724f91c762fb915482eb005c0ba4719824e466238bc34d211d114e22992848e2b3fec20d470f840e082c0f09240821b1474086470d80ae40ca06ec0dd17e91c2e20791af2062118a384c1ad2605000e13780028df701541b9840f07551bc631f870c84d31bc41e982688de320341ec83df1b91076631e864503b11bb615082308dab0e5c27491aa8d9723f433d418b83164292363c57b21ea2f4c0d446bb89e20cb482346a78bee4cb2113c65d077215ec10b85b68317062c1134607869a0a641b142f98cb60be22cac60f0fb1062e2ca91870316205a2e4c3252539062e2ca85f7059221a443685c9163a14bc34486390c6a062c29f919111de389c34988e51fde12ce0f08e768317062c2ca85f725d22cf40f48b03030212cc588835708ca2c9a2efc559226917262598b110d4e062c2ca85f706ae2c9c2a08e17253a1a442e48b3d0bb6177c19089d905262cd47bc8217156d17260c0818b164e11949968b028967172430384b28d7343fc7f746078d72181c59788a9119d181e35c86070f7e40f42eb8b348c0f1aec3038af28d77062c2248b268c0f16542fb86b90c0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b846e5821d10a6387210ec539073e08746d84e1d9802112c5ee4dcb9b962ff2570c53915c2214c70e839f1c4708740344e1d889238662278be295c3372c57086a7089e300a6e5c6570cea1efc3c185390afa377431883850e96115c0348dcb043a2b4a709cad7067e29aa6b5c801070a40ec7004d67867a35aa4b4cd6712d12af616d8abc9c1b14ec4294e0b880e1aaa704c44f15f925962bf82170b6a16dc2ff83b920c22592702c57f042e0ee42db481590722052701c77b25de189a700c339119528d65608b2f157d27e619e81f493eb195c2be89f521da18c456949f58c6227d24dac9b5139a07e451a402195ae2b4c0108ad493ef07ec17689f7090627e26ffd2510eb92af616f8abc993f157c64f48f791ee2b72179c4590cae0bca6fdcfdd0afa2894439c1f3070a17c2179c57f00460ee42db82f309691d9e1dc87668b9b1f1c2e6477d8b0a1df22c9c5f510e51536274859287e315341f848199032452a3b3c4e30ecd0de621383788093077c0244b1d837605ea3e3c6690f8d05d6016817482170c3408546bb84f6429c13c466380be414a221c6630d7506be2eb844282df06bc0b7425d854e0972141c0e905050de60d583788093006402442fda5520bf22f8cb1d0be2456a6fcd2030315262e4c584e909c6261a6fbd30f0c5635c26fac63f10450ebe02c83ae9be719241bb848f258537c619a833f159d04463438649237e04426f6cded1bdf28e419a8ac09bdb0cfc184419f870a067a5c1cded17062b8a6f6c33124b937ae6778b7d06662b726f4c45906161efa6f3cbf109062fa26f0c2971e510b5e13782d69b07059c6f08c9293c3195c4f049299b0624a448944b18a8212c2494c335125135ce1a08d729adb13a426f8b0a922b0d046b689149bcb44b48c490609bc72ca42748b0496c7195432b8b629bc305a40808166837f07040df86969a7734ec56f4ddf86660ce45bf4d7583720a6c05f8be49843388c7068c211dc128466ba8a109b13195c6c44dd58d2231ea6e6c36113520d3c5f24b658ca62d92564c33f066a2b226e1c45b2465147e23791b90a3e45746ac84ce97572f2c5c78bab1dca2eda525ca4b066a0ccc5184a4b94960cfc55241c3838606fc2674a5f94be368e5648335148101a603482231ef628d26c1c3431adf0cdc5194d6d867e3682122c2df04892d9632a865716c933de67b82749acb2984682417d82fa46b26afc5fd228533ee67d8d5096972ae41998b4a9aa3291c19a8ace9a632e141d44d258a9e496a690d0af163d297e199833f14bd346e0ad83609a33154406b4d1581e2079a689c05300ae06822e9c1410ba534462398cf89a1f0d44309926098570e746154d0594860cd45654a61867e0ccc5304d0395ea062c1f28b1e99f70cfc5324a0d81a202fc16942ad855a276a49dc93b141930ae2c283a5185527f64fe833913ad04f609e831497332e642718b9c96ef2ddc56b40b5816a2fbc26f8be6931735444c54cf98ce24aca67bcd6d04ed29162f9864d148933ce90b835e816313cc058477d8b0e1df2648c66b06a63242677c33106722b22676c5290d1133ae00b80a899c302dc0c94cdf88ce135a0e2c4fd239105f6234852b02fa040c2924147828e07124d7c9af06660cfc4d94aaba3da457455549af93960cd44d74cd9937a275266ac64f08d21922668ccc5006130ae3278b3d18c5284688a8c2a941b28342718a10999f014c0cc4ccd86a2035a5c0cb810315126e1b88eaa873314dc666849b09320e640d24ccd8a6e11ac59e81a507421282469c27511a609da664c01f20d13316985849a99870ccc5df4cc18386035a65fcefb087e1f6265dc2e7255932de60b8648800b00143d8805b1c31162e238858a996b0e5c6ee4cb38e5a405a400c4ef100132c6051853b0339067e29d819e995f118489b4cad84ee07944694ca983de0952653d13b0f8523762ad88b30376111a122c24511b932963358efb063e177c2ad8b5d26350fc62a883f0994319a42ab86968f2b39ec34a45ed8f021e542f646298aae18a264fc55d01ad32362428c8c993b327420284031c9932767d184071ca1326e20184071a613236646869699331fcc61f4c978aa6186434c4c918aa61a5a143c6690aba0a1a647d29726424122646c731252d30361a68c0c990b2e141d54c83982e0c6263fc0f105a931f654782509047190c32388228ae314e42dd812709fa15c4242819a98f7154c1b18c73859a31ca14dc1b9053531ce5ae8c2f2231269e07880aa802300444d34961802225824aec01112b9268e00889a2934300444d040af802202ba386c0110e19069600881a483d700440f5440d802210322c5c0110b150a6e008829a98d300446344c718022390217dc01105f531be008933c98c7004492c4c5f8022464a62dc01121b9314e0088e26989b00449654c3f80224afa617c0112319305e0089210981b00448bc4bf5802240825f2c011220d2f3e00890d896bf00448ba4b5d8022407a06bc01101ad00c60088030967b00447e84b3b8f1a16d259ac7970f1921ce16686268fbb153479d46d59ab2149a314c6690fba1a6a2c9c3970daa18a431588730b252cbe6e191968ffb07ec82e43f180221ff42fa855321b2189c1f8918c964f183c2f1450f93a218d400f898d10ce07860f0829d84ae39dc14e8694833f028c8ad819f07c6) (ReplayFast.packedGroup 6 0x4e009821d154e0ccc5a0421d86720cc4552419f8a063d8a058c15b029a0116237866914e9004e0098b808043137c597401184060042009c06900420114009851f043a033c19c850a804308740228021002602c428f819f0ad613dc22f456b86720cc4567844f158d067e06786570cee1efc19c876b0eb219cc2b5856f162e116c7df902d215e04540cf456f8672113c2fe8b291a7a2c7a2b5ce091609147e022821d0a3e38342b5454b810e020c13c45298566365228fc0690027011410e856b0cae004c6f544c58a5a1a6a10ec069102a011429d8991008a008410e865711ee37741c2847d261e232223ec4f308ce131210ec021008a195c10e86570cee1efc3cb8abd1bd615f46ee8dfb08fa1ed210ed0310d4a2fa2023c34112cd0116022856f123101162a585fb0cae087433b87bf0ed61d64010804709ee14a428f914111920cf419c83310fca24cc27580448a97195c10e86770f7e011c01086ef0ade152a377c783206235aa2a5c8c90fca195c33b87bf0f061fec70045298c9a3fd228fc5290a96147a267d275099d08762b786ef008e195c46487e5108623dc275838f0cea1efc3ac90af043a112c7e9421d8cae19d43e287910bae214c10e852910e70d0456c48439192195c65a456f808e008427b85350add1bbe023802110020e148188f3311ee17ec8a040478dde011c42184ed1acd210e377804709da25a2377c047004240c4377867306723efa377c047004240c47c846a59c0e2b52023c6a5008e359c22487e4808b116c81690af1fae0f94284804501f606c437747d195da1af62278af48d4b1a94023830b86720c2a352c843008e0cc419c86bd1faa1efc3ac86a5157e11243e88b169087011c42180208d7b011c010884306620ce435e8abe90870cc419c903115811af632b8b2f19dd011e03480470fca11244b44397a5ce356435e40478cae19d43df8759008e00841cb84fd105e42bc1c78ad306662dca417cb7915b113f62fd8c24873f335c5e7933101ad0e5e818924a808f37ac32b86750f7e1e0c4fa40358c8239dc37f869480430e5c01a804700420b841cf84e589d613f2170c4ed09ca2c2a01ac047006a033c17047e98a66214a170c2e10cae008433b87bf0eb21fa41cb882f0fca0cf482b8930905f0cf449747e985c2195c33b87bf0eb20e5c3f48f5714d2415c6ce47e9808e00d4179c535132108be29a8852806b00841798035072e142a01ac7e905c2011c03485f90ce60c9c28180350b4e1ec201ac0a304b206044c687b1045e00d23f4c2f30ce60b8428186570cee1ef43b087bf0eb20e5c3f4882f2022120c08a832702c604b41e684b4905f2c2c574844d16251fa657e8ae7089a2c121c6c9870772263a179c2f3008e195c01086770f8a1e441cb85d7067a0e32179c0471c1a0b840238657004219dc3df87590ce60e5c35285d705e60cc43f442f38cae19dc3de87610f8a1e445738ae905e62bc23f4c5030fd20f941938faf20be3ec4563854115851fa657d905716111a9629788528b770acc8a9827a85c3008402382e1073f05ac2b542e1872e011c01082e1073e142e6b3844f11b50e7e185839f0a6e388a185c3310dca2b1a170c04706160b821c6c93112723814480430b8a6e214a170c0470be60e5c01082e1067a195c33b87bf0ed624d4498892d11f620bc49942e1808e06a629c8852808f0084185838d0672011c58684df15fd011e32b86770f7e1e5c3c1857d1bba3f7c8be8385008e07cc27e84df03522ba417085f11ead13f62728af8890f35b457c84e315f90e361858021071a0e5c46586570cee1efc3cb857d144a3f748be804705c3195c33b87bf0eb21ef419e88c90fd20b84498438d890e37aa170c459071a120c17086a8890f0c2c32b80210cee1efc19c8fdd03e628941c287970afa0cc403485f1146902d609380b486170c2c97e439786720082185c06900421a9c2b5421d920e25944b640218042205205ac535034202748e585bb09fa48ac35240218042195c33b87bf016a05ac10e8f2f061614d40cd885302d63cbc03491d50cae19cc2fd91cb0676121c1cb8bf308962f621cbc75908b240441cb8acc890f01e447a43978af22af43da430b8cae19dc3df8759022a120c2438ad7070a0e3c19f8bd90f6229aa10ed24b02d714d409384fd03361a948ea83a51df2392205ac6570cee1efc3b58783004202d40b5821d0616472c034430b9e5e1d645708b74843b195c33b87bf0f2e1d643c181151bce120c2be903b1c420e5c5ec88731c2505ae01086570cee1efc3c1876b016a2fa432b86770f7e1e0c710875913ee2b5205ac5350b76049c27e884308ae066c352816b070a40ec5fc911d0a15008610e80b50cae19d43df875900422f9c5f7905717ba40441c287b115b50086010821d06162f7c29d85f910a629dc0518d2308b2113c5f94a77889e29da5efc21d016a00841858b770cae19d43de87610f8a1e443df875920ae0bcc5f085d71c310c2e2248bd70a76214c2278bea80430874010830a96eb2fa45f8905717bd2b863c18df70c622f5a185c657016a19d43df8be717de2ff422c857d06162dea010c657043a008405a80690cea1efc3cb8dfb014617f45f48bf108b2348a010c21d016a37ac32b86750f7e1d643c18e2100420bb41998b750cea1efc3ac8b2f09062f6210ecfcb0a72)) (q (ReplayFast.packedGroup 6 0x246c1c2844d1a422c12489c5b5122635444c0c007089a24a2489c18b0686195c48a86750f7e1dac3ac83430a6a1f744898929946e0cd455f491392260b8c6f74913947a0cd456242e39fae0b8c81645b5868606a400992a70e5619cc1a1822f1f7e175c1a1822f0be6193494086570cea1efc3e287bd0eb21e4439689130b5615e431e891b1a0a16d42ff8695068a0be493d491b95fa2bb41c792949227195c33a87bf0eb20e1448984492529245626c91bc8ecf056453b4007800e28fa286d2a70e550d0e1a1850d0ece4a9c40f872b180d1d9e2868343254e207c3958767123624523b3c91b06861434953881f0e561d9a48dc81f0a1a0d0c953891b0e5624a248dc91b06660d0445184491299246e1a1850d103e13ac48d891d89ee4bb248dc6570cea1efc1a08759254e0cfc395891c86871f2c1a1891b0682112c554491b8896250a485c90b15610d0e1a183410a1a246c225897492370d0c32b86770f7e0d044e587c50f221d64326844b1212260419f90bb123625fc2fd858519da01c44bc838517bd272e1a1834115c12566199895886870d0c225844f15d90d0e4e58b4f06860cdc33987690bf628ca4e5c9cb0cae2c5c5a7c44b12592c5e1c286770a1a0d0c3df87590c9a112c51b85fb09d633b448949cb8a1a112c573494186820ccc4a0497b924e0cdc552494592020cdc4e5491395ce42bc575490b889a2aa23b3cda114611af61a292308a1b244c40f81c50a1a1af42eb82c90ece0d8c1a2897b0cae19dc3de872d202e0d04276890a8ecf207c48986bd0e764be439982b317e20b240f485d70a1a07143fa84f306c62c5c4a28b5316aa2d443b38b4e928b11244a24b17868a19ec3de872d0bae405c10b8b17068225fa58bc67b0f7a1cb41a290170bae11241a0890a92f713b44a2c34112891af635e850d12f6113c1a0898292f7143435e81c5068225ea35ec449038a14342258341134914360e2850d15521124558450d838a207c48986570cee1efc3cb86bd17f22ff42eb873b03d22fcc1218b1703160f942864bfd97f2112c5fe46bd97e2207c4898c310d7a175c399873b059207a415992f90fea13cc2248af115d61d9c57446bd98621af42248c31838a21ba0d7c385035d2fc65f88c3118830ccc4824c3186822fc60e289d70892273a489cc4112262fc448d49139882244c2248c30922735bc4894c41867e24a2618c1c506822482612c44b15d930869608c72983f4c94455c8ab1251306633985e4980f35cc6d24bfd89da2ca25fcc4ed15d92fce2768b24962f13b458b4bf186860d0451b4bef85d22cba048c0e101212fae159915304e511460aa845097d3230c0f380c104ad2f9e90c91da97bf13ac8574453836a114a402c0830fea38cc4024bd98a5a449248fc623123d2f0e012802908f12e961a98ccc973f02fc78344cf89e64682266c4cf09992e661358d9b046a36b248fc0f5185d247648e891b20ae247a2f6c5ed1c41146e2ad851b2032035a26dcbc7174a136c5d94b79993e314a195c76b0f2e0cac7eb42d793e22f0a029c05305ad0e7e2fb839e86570cac7f04b45973e2e845d189f116892dc60f7829c96870d3430b4b3587ca2cd259dcb47089a2d0a4f0c65513c12cd643b8b3521751a6e2bf869b05f127c691d8d97217527a64f889ed089a27a232ec57d238a2cea232c54108c9196632e8b670cb22dc232ec65b0cba31025bac3e50a8232ba5a0c9a70c4d281606880d3069e325a0b6c21702da3bca421ca0510852cbe2378d48828f035c64f8353028d2be6964861895c3113c225897a80033854738800095b73f8c106869495af0d543ca43bb82f606ec1dd46dd806207ac08084d088bf117c5c5437786ee1b7256acb9909be13a45d4417d9c8e05f241fc83f0d170f6c3454acd9aa60f641e98fb4829305240af4abda2763ff484a4aa78336068405480bf20910e0e323838294ef4aac0d048c3918609d253aca7518620e3c1c98c1894eb0e441c98c068dab12ec36a4a6b9b8e0f547dd4a358be616aa514d13b09a51a9604186a4944b135c0a784cc930f261c4684a098fca28ba2c5c66d0b1600c2502c3db07aa3e524fbc9f70892113c50449f7945227d62258a04938f17cc2c485aa930f060c11b8c20902b20544c3496992d236524ddcd5b07b626ea4e1c7af19e5270614b82d293770f346ae49b99b360f3c6cc49b39ee60f347b749879f520f546de496987aa3d7a4b3cdcf079a375a4b2d09923e20d8a3fac7f52516363c11c8f348feb3d643fa8f2a920f241c4e1857f138124e66c783d51e95241e4e389bb136626c44dc8b651bd219d247dc059075923de1d3826891eb169c1344075850201d2465c3d51e711c1e3838d9e857f367c1ea8f7280eb039411c82bf218601d22d7c8cb0b5d1c8e6c183608e0f3dbc1e88f728573039414082b90e461adc38392d091b736341e68d8a9137226c71048cb87b60f547b548439b560f346d6483781c6073a347c68f06c51bbe3778836902b0f7c1e98db8870719141c147fba3a648146c047e594160f9451147578f161d5a3efc449183d1bbe7e487de8d4b022420b469b868a37f42da456f87261f0441d456ba2e6105a28fcc5f182e1f6a1f8c3f10ae5142e2368c8c88bf2e242a08b8c843b47742068c6282d740c40b541db883a076c40d81230252317a008c0112589) (ReplayFast.packedGroup 6 0x7cc19b8df90cae2a923eec7dd09ca07cc4a247dd924e195c27281f31bf11a6e45286ba8043195401044e58222207a1f8c7b70caa139433a87bf115220f2003d239000d07b629983f0806b07b401a458d805a34420f8c58d03e117b63278f108a9b11ac537420f817631ba001c20f00050c06180819c84e3204c1388ff48603068408192968493154c79d4235a37a346c8b241118ce602742f3924f0bda04442fb82c90f9223941b1834f05f5044608885ed049217fc3078823046a2d9452589af0cee28fc3e2818b1a0a1e4440642358c1e202c308829b017e40c45fa854d0d2226bc6c482348493044404e85ed0492208c34d87dd067e0ccc91c8a6326260c023eecf85031615f45258929000e26bc6da8a33147628f416f8b748d3740c434d854d867e0ccc91c8a550a9a295a34dc18b1462292c87c89ae84930274088888914be09244d7845d83f60cfc199923914c60c061808a58849324a42248006846b062c5258d050cee36d43e287bd14661e44396869a822317b48138111069632fc6488bf4822302742f690270a6a1f743398a5b11b641844f485e3046a0d3c1a68667051a49144f0881301ae2f945ae91bd0a7e024c31384d902b622742b882490d0619d455391e70f7e044422e8ab491b7409c6ea8f3a846b14d48138a5b0fba41844f4834f10264aac2f18667051a49146e691bd16ba22743138571074e479c242868304a24ca442185af046a08e446d4ab596c6368c33a87bf0ed60ccc5d54aa98bfe298647486949317313413a4945928a19dc3df89578f06388440b49458cae25022f6c5ed0ce602742f3479b92ae20822f6c8ab115a17b452189448bdb22ac39d82430f36262c0fd8e170bfe17b440b498b93161e6e04e88ab059220842fb8a610bfe183c0c5879b0f8a19dc6bc8ab494c3385c4554a5b964e385a521c341188128fe0fd8d9314c128c651f8a370a9a28e24f8cb5d0c4d27a663d8698900f28c45198a43147628e416f857b09be201a4e7ccc3139e0ccc5c749cf889a42c24d0c333171508ee63a8d07047633a24c5c09d12af0ccc1a0895693030b246bb879a922724b419b8abe915b0b2483a4823813a40d404e8ac88e2f07ec523435f850a4532150c23105420d7a357ca8f0e35094e04280890a4508a67168b00827313ac357409d915a02745038822813b02742c288ad00e217ec2eb8717027240fc33786bb00aa094c1d488c304ea0dc404b82d5217208a42ea490b89fa207a3ffd0311231135e91e846f09ad174e2a790610b86174a12ac04f02c1065629787fe813b306409c890b104619cc2f988ad0d4e264495382550b56190c322858719ae1c7404e8195032e430401842558d4e4a9c4c885f30cd6193414e871d04ea027415981972272095431182ff24c10c5e0a283169217208c29a8991115b1c5c03448a580a22fa243fc46709e6268226bc30d09ad208e38b881e8fff155c7c44795877209ae1358b991b191d2632187fe8e2f493c09c46bd88ce0e7467c851f874a0e7428f45c1a2963a5422045b599d6204a2bcc53511490a268df859684ab05a40af81410a05094e337903f07520dc484d8e770ba907c617281f0841b19bc106836f04aa094c7f18ca903da03541449333098e208a184c30919f514362ab8efa8a17214c2f2440995aa0cd42e0434393160cdc56a41af8c3e1f2a0b5d03105c104e61a18139035e06a40b5840885c718fc28541af82720b8c0d784099696242c1998b3a835f0b8c1a180130c9a17cc9539281035e1c5c39d42e38686193429a887f035f292c09cc3430c9a06bc2fd913f05c6004c0d78579027217ec32b86730a1a186c3b486770f7e1d2430d83850b6a022c4f483330812273a2dac5fb207e4ae2286c50d055910262268409144e0f9450e4309861226022bcc3430c9a06bc2fd8ff485c70b8c0d7c9af027304e41a185790b6a06bc50389128af30d0c0b58139835e0d0c32681390bf615e47fa8333252115e609c85b5035e1e5403885850af20ccc5a245798cae19d43df81af05b604e43ca80710af21ed42c2864d0bf6296c1a186bd1fea116c456844d182227c460748ad988e27c462247958d7a06bc3ca833308962e1a3cac34300260e1435e8a5b027217ec47286570cea1efc3ac9011215e1e546048c11115a19a44f88c0f168629961438b788f2b112c35ec343002604e42fd864d035e296c32b86750f7a1cb43df87590b6a0b6c3448aa9070a01c432186450c7a16242c2829d2572202c13a8195032e299416081130d7a1e5257ecbb5215e2e72554c33314ef2eec8578ba294cb17ec2c48c5f013a4ae252dc2e302711f461998ad485c713f41a14139835e04e41718309867e2992171c5b519f504e63e88343035e0cfc29a89150cae19d43df87590ed642a4184813905c6272e1998a5a8fa306bc19f89cb035e16d43e84a658272113491c49cb8fba0d0a489c33f0fa304e419f9239089a29922dac34303520d0c95385b5045e004c39d84fd0e2f1c5c12b45b58c9a0d0c2f992810bae06bc2da82db067e0ccc5308a5b1a9e295a2dac1af067e42a20d7c343035e14e4326887f0b6a06bc48987d10b6a06bc4898cfb089a4582489c16b068506be0c585b50686195c48982f309fa3edc33a87bf0eb2272c3398af515ce2bac4f890af035e2bc24e5c6750f7e1d642fd86730ed2))) (q (q (ReplayFast.packedGroup 6 0x169c79340df884a01940778e35080a01ec78080f31eaa036455a8f27007e037c13086bf0d8a1b243e782830df21d547ad86911eca159c7f882a9039d2ad62d385e709fe045a2d1c181030a3bc408185a290db21b48ae498d8756099c20083f71d1d23ce6ca896907b643cc7ae48678cbe3604893869489672634259886689bb13744794aa9a4c62572552c53b13212a7e5e88333167129ae07191088a17142c2f149e194d60f7c4f04a7192721fd41e98b988227190c322811290c7218c1ea83d31afd218e6bd83df1e410afe43182be939b27349844a2d9a2608124e6c9cd1d92398c52449cd945a3b2454f416b8ce605aa389c64d1d3105ae0b58fbe81671c4c059493992720f7c1e98d8c8e27461c19346998406080401844cb83c6132a28ac9f313b910362f983810b56454c3134381a1fa189a1bfc9cd06e60e041bf905f0a2a214a1bfc5f30b5629c410089cd06fe00b46b08699087239dc31183fb09fa10342318079248202fc389440d8bba461c193840d0ddd27364e683f894e3413494d89cda0b610e434c440d8bae46c2149c40d139a2b740fb8a70849f0a4c1274a6f80b6015435d4a5986723f2a52bcdbb1b7e141c6b449498682252251fcc7d078528ce5a68333157528c688691e286ab030405f8354944b170c90243e9a0620fa48b849f180fe38924f4ca8b03c90b5606880bf05a927861e98dc4849f40a41278d80938b035486849bda3d240a24dac0c1017e0d5475048d18dda4bbc81447b391a20f543d949ad9ad20f5477a49a59c9e0f546954981a3a64814349497b8c7a1d22008c539024e00424a2c5891289259e57c8d8092bf00041e687b2929b49c49059028928b17ec35d439b8c9a0e6c1d1859b182e268a49dcae1134924d62fd80190406028495c43178ce2305c18b8030920f259c1ea890587b63f022c4c5fb0b1208042d548e38c86236459e47df8ce21f7a1cec66b0c9a166c1ce48df8c962742024c5f325e6012411640af8a6202ba0edc1db0139236e0268153190512261168a8b03250e961cd83a3182d0e761d28489073a32da460cfd9255122760fd856e90b7026c07a43e187720f8441d4717856a0aac52341f983f21c5c4e241f983f207f44ed481d99b226f40fc8a3c8b7f16fc96c48078cca192c67083148fbf0b9c95747dda52635023e3c71b07f91cbe65f85611df513ee27d903686930d241b0470588b213746b8462d91822b441a0895e8ad70c3c524833515a10c3e19f830e8a3b07f42b7451b96562074583450f982a1f7c62c445d98160ee460e441382821f641a5872f1ca602dc93f9316881b16444da4409810e020c13b43f385663f9c027841e87e30e4c1c88bd6827b0d4c09e429f8012004a14cc04f0759027e1d688fb013d08ee6ef8d3a830f061c0f0c4e91a6634dc1f8418791c6237c1f841718ab20fca090c53b017a067409092968013061c0f08009135a05c20bfc3c308763cea0b8c1870012193c0f0817f06c614ec8928a0d02e24cb20bfc18700120784996834f02e314ec09387190336104c95482188013061c0f080090a1e236a004c18703c214ec206868905320d942c8820700121fcc1a7834d10b60a7c11d81711932026405e8121016241220b8c55d0e0a1f1c0bf81708477061c0f0885b00120d341a787f30b22081c14c86730a761034344829f11ca060420491d5047602f404c845d193108ee1b2815b0475117606185031c910a7e1b2853b0302066c80c8b5f113a428c08a823b0c5a327c3e3817084770d940ab835704760a7a20dc5590c2a490a206c1e10bea236a14cc591040e002442d818703c214ec339835b05321a246698ce30232103416685e6881b14ec344835b069a326416981b90ad2140c68642998012061c0f0853b0d06455c80c834f013202f408190490bea3b7414c86690aae11bc4448a250b861eea14cc18703c22394004853b0d06455c80c834f013202f40819049022a17d476e82a70fe60d3442d862d0fba19ec333840d0f8a33ec356861f0bfe490c28d851d0ad64c9a004c85b030e078429d83630836026400485f505a62d0c14c91590fba24ec22e84868fbb201c19f89050fb9201e5b28673120e1174403490583f226ba004c00921de1a5220dc18703c219cc1b0859110b60d8c153853b017a067408a8121083617d45069049016218b433d87c50d5a33ec554861e8837002434b81bd2092147420d48f1907a1c32316c93b0c5a121a11dc36502b608ea14fccb918ea33a414f8cda91cb049404f48a9a092048405e48a58fa2121a42dc8db030e409c0f0853b0bea496c96085511baa27c241ec02f11e11f7633d87bf0f0616d6710818a83c316440f092fc8af315e42da904883c3061c2c881110f6e410c1648363069e07843468e1683c317dc16482fb03c23fba3dbc20702210fc656384e91581061e40f87dd030e14dc3278fed1155061e40b8187114a0d0432b857d066643b4482418787e222ac3ee85fd102e229432b885b115e20f419b86770f7e1f143ac876b11ca1f2c58885ff0c022b2c921853f212e061c0c7920123862b142ab87b690b7205c1f88935125e13a46fb43f187e21f74692834112820ccc42d865712a219dc26f88a90f7d0fc63ee8d2507e123962fe898091b7164497e48a5928225ea411c333129920361a28cb28fbb1f741a087dd09ca) (ReplayFast.packedGroup 6 0x6c3b88f5d011a3f9c141403d807a3d74027807b019a12ec1e68f5e80f73c0407580a51d1e3d940d5856721e21bcc03d80cd807a3d741e68ffb1ebd01ee01e8f5d009e1b7c1e68f5f0976040c7b2403d814a3a3c03d803d1c6901ee02a808d081e029c50983730752281c37d404f9ec60f640278f5c807b064401e4061814a3a3c0c6803d814a3a3c01e80f91d7e03ec778808b10d9013e1e980dd1ebd00f601e8131029500f60a580e1014a3a3c01e804f1b2a01847b091f90d8625a436d86e30ee204747b2824708f6040c07b8d810a050186027814b01be3fec4b4404f89b2052c1c280e1014a3a3c0278f0102a63afc0958f5f084a01ec7b08373019a037c03040cd834e00f40668ed108021b5a030c08901c2158c2b38f65086e0434778844900c20294747803d011a023c25e816f04fa33047ad407b884a0184070803d00f610141b5808f042a1b0c35f86db0dc61a8439a811b25a60b741f584a9095e160c319412b82963c040a98ebf034e0294747877102563d947fd85671ec21014066414b814a3a3c01e808d1eba0f6c3eb8d950d861b6c1ec8f63029601e408d82ed1e4d052e0528e8f01f21b22098cf63011a0f7c2b2412b81c20294747803d0976130c7b28ebf020603e437086c10db21f5c047811d1eba100423d804f221d040e0528e8f0946130c23f8ebe81bf03741b984a31ebe029474783d312d23d8c027870b09e60ea471a8f0102a610041fb8ebf0d861b8c96940dd811a037c06e856481bf02347b280df22a204aa06fc3731ff6040c26a85050a32128c0528e8f084e04c475f80df08a504c605284c30a36467c02783a882073fec251808d0802103c71a81031d7e454428d4103814a3a3c0da92850dc21b04081412b9b2a03747fd84a3014a3a3c01b8ef102561004207851b1c6a038475f81890a8a023a095d1b106e63fec26a8f2d088e0ea41d3805b0bb202742eb850e81bb4cac06e410781f212ac45e80fc820b3afc07c80fc82070fdc78040f781ee0dc48a5828d0785040620084050752015471a40f79eba03dc14181a31eba158c0528e8f1ff63d842018f01019a38d4124825a81ef03dc7ae8f0105063fec3648f5d1ec2100c211808101d6158c0528e8f011a01840d380cd1c6a020c12d81810546442437a86fd04fa1d0c3aa80d706d2115421e86031ecd03de7ae83d91ec502960528ebf029603da052c0a501ef03dc6ca40a5820e04147af808d033e014408085550aea10ec081802d014a0f0c71a8f2d03ce402c29985c6820f04b42aa819f020e365402581c50255041e02884c0820b01441e98f62820302342b280f780a203761ef8f62814b040475f81031de206b407b80511ec6067c2b184a502621b8c37b80dc80a315540cf8cf10ad201441bc8f5d00b212541b8862f218e4b0c08285330bf21c5454c85850cd901460cf808d0aaa079c29980a50ad2014427784950c1901460ac8d9507da1554028856906e218bc1d68103020e3bc22b4c15912d115562aa8f5d07b636542b481591ec515a648a819e8aab02342aa8565a2a236522aac06f033e14d42bb8f3b0ee225a228dcd9507be25a42618f6281bb03747804487890e146a2a2d16b0e111306037816687db0f6c7ae419f87da067c2b443ed833e3d747b1855507ba36520cfc19f1ebe0fb40ac83d51b290fb67b183ed1b2a067c1eb8f5e87db01640468fe6833f01642d18cf1218e0dc41d484010d9a3bc4362862f005604140808ebf07da161433691bf0cc230f40cf43ed86e246c41e383c524d644047b084a301aa10847b287090a0e1b843a183ed04ae211a083c1011d7e06b4083810506e233c42cd87c31ffe1ee48df842108760f1c7b08f650946130428387091ec61ba42b287790a891b362d18059218e0dc41d485f9010a040c62f85970d8b168c02c90c706e20ea42fc8cf11fc9168e2d186c51ec5129625184a5078610ec7b24555811a1552362c08d07b20f7c7ae8d9500b23f9a30ed149236a40222e3c4170da242122d1c4950ad33d741bcc15905070f6c6ca4261a08623c2077c4c10972329a06fc5671e01023606f808d1ec60f7c6ca80f31eaa0f4c7af83d91eba091c7b382850852030c1b883c309463c042b480ef1c6a01ec30e80d9017e452475f8061034e1aac1419109080a3a3c2d18f6081bf02347b183d91eba0f4c7af80c321e6171c1238692811b023406180df048e28942e184a3097623cc8d88f6501de327471a8f010d8a1afc3b9837881bf02340618f6701be09847ae90f30b8e1a4a141c18d20d64b4a130c0df1eca10a406c83db1b2a03cc0778f551c6a3c0430e84070d8a159c89040df8852023406c877126563d747b083db0102100c6ca80f301de054c7808f551c6a3afc362828500c2069c843408d81b225a47af80f301de019421283cd1eaa38d47808f5d00f6023436080df1ece0a1436640df81e63d5403284251e0203bc71a807b011a1afc1418f5b01be0982366c6cd034e1b260a98ebe81bf03cc7aa80ef1c6a3c0404687cf0d921d5421280d90ace06ac22a861b01bd1f3e0618401080a3b047b0408d809e1b1420084051ec20dcc04683a9092a3a3a362c3f702b23a3a06fc04f01de38d403d8f0101e63d54212806501be3d841b9815902a63a3c75f80f9011a1b0c35f86e3050603f47ad82618d223d92046c98d011a)) (q (ReplayFast.packedGroup 6 0x2b47e28e951209038e7b883db1d2a3daa02fc0e500be169c74a8f491e3e08dc01c80e31052198a02fc05f09e90396147873f1f8e42cc944405f81c6017c1ed85631f7a4a241fe83fb2166014c01680d31cb221a498a9109030a3bda070c05d0fd206cc2eb85f30c4e09f403d80670c36158c6bd8dd71bb2374c6cd80ad25123a540758063051e42cc0298dc91a5e21a4705405d8fd206cc2eb85f30c4e09f40338f3b00f6186c2b1808100ba35ec6eb8dd91b3602b40758063051e1aac20284031a5e3724078917080bb1fa42ee8041141206cc2eb85f30c4e09f403d806700ba241c7ba85a7046e3d3202ec7e90366175c2f9862704fa17740208a0901ca03840338f3b00f6158c056805c81cb1a2c78185a7046e3bfa070cf77046e0f6c7a785a71f8501762ee8a0900e6042c2eb85f30c4e09f4070828f05220a2c2d78f691ea6169c2cd900f00ba2c742cb898681c3017c040861b02e61b4c05c874d0eee1dd42a3860907ca1152007c05f24323e0c3a386cf0df21adc41b800f06b23d243d78fb881b7036c6bd80e91b59036e07280e31e1502b60d581b1036e06d47758f171d6a042494b404181c2010402f87e9013a169c03385f30c363cec48280db233a189c07390eb07b63ef47ca8f6b1e32020411c828103560c6c38f8e5904b202b206dc0410fd202742d385d70c4642cc90b80db0e7e0f6c7b540db8fd202742d380410d16019c48281ab00821fa404e85a70d16010402f856301c21fa404e8053216626fc311891714d6036c3bf86f3067a20da070c7e9013a019c2f9926507fa0fec311802f0036035406990a104260dfa020c7e9013a169c2eb807b00ce17cc6bd8dd71b9206ac070926507fa0fec31190b300a6485c017801b01aa030c6ec8da71a5e366c85082cf05160104203806304b21112070c07b1af6019c6eb81ab0fd202742d38dc90bae186c2b18dd3032202040ec86232166014c90b8dd91b4e34bc64d8d9b01c20a2c0d641d980ce01ec0c88dd30fd202742d38dc91bae35ec2f9861b0ac636b40748627080643ac22a8d9b0e9a018c14081728367019c2e7410b9356267c1f2898482071a5c085864880f7019c3f485f30bba175c15981030b4e01e41c090fd026602ec2ba9265123a05740a9920506ca01ec33583190706236a03dc01300f62a7a081c5d70bba1fa404e8a9f0566019c2f98573038a15d479d815909ee05740d991510b76403c8a580bf262a086c488893f020624940fb8f388367019c2ba815d02a61fa42eb85dd013a2a7c2f99289056619342d586430c7a25ec972807b80f600f2033c55300ce0a0c2f98551179e189c6178691041e193410a80678bba06cc0338a7883670a0c0d940678506019c0d9c1d90545019e00987e9013a214c29a80ad0a9e0a0c32685510aa6343c33580d722ee41340d9806703ce03d2151c5f306c61a4431342838a9e1ac42ee85d7002a009c3f482a3254a081414142a39dc6193406481c70052175c1e58015010e1fa42f98689118615b412d4283818e009c116802901920f0c05d80151fce027447c88d50f2a20aa13ec2950091096e87e88f483cf19340f382c9042b071c40f41e78bae1fa404e904d24d643f42d388530ada09a20ecc5510aa62d720e6c2bd1ff106b603186aa833f4a2422085c103b216aa0c4c9a5135a062441341919bae10ac6e9418f895a0f64000418d953e0ee450d416f8c9a10d20b1c2370b61052e52789c9136207f44f24131939a338a095c11903920a4a08ec54d19a1046e55c821713b5044e0c58acf02262c1408e8b1f08b6046c3268df10f96291c38985fb15ea340c7fa8b291bc619ec3df876b065614247e785ff0a7e434c589411d823633ec2fd864d25021f2a08dcb8316620a7c18f8b3108320a7a089c7cb02262cc429c899119f5044e08990311625044e0898af5072219546ee818a82271f2c32789d11aa1041610b803c82070ee44cb40df9dba037a080d2d71b8103f66178e1681f714cc29a84e481ef46a416240df85a630fc89840dd8462199c91b40cd8bf609e2052c36513820d82046c579115501ee64e8a0b042e2d62030c8231259013e06281bd022600c201ecf01014a3a3c046804f0356018407585671c6a03347ae80dd080245c40c081cd0dee1b8c01e8f5f00f6041201ec0611c6a03347ae808d01ba10048b88055015200f47b083710202281c1d540dd80c238d406e805f0a510376027856701d600f47b0842b035602040528e8f01ba063c88440dd819a3d7406e8ebf00f6091c7b3828501f63d5203dcf5f12d20f4c03d40dd84fa013c2b380eb0356023406e8f5501ee186c07d8f6701be1b8c37b9065039d037e0528e8f01f203347ae80df009d03ee0308e35019a3d7402a8cf105163d441b6920881ef029474780f9019a3d740308e35009e159c075803d1ec210ac0d584550e9e1d4c3a886e30eee1be496980fd039a128c7af818122e6452c02e843d0b5a3d9c423860481bb029474780f9019a3d74027856701d600f47b0842b035602041af8f6701ba11543a786e301bf4b4c07e84a309363d7a06ec0a51d1e03e40668f5d009e159c07581ab0552073c12386f71ebe1b8c07e40cd80c238d41ed852880f7054c7b1404f809e3d947b180a507b20f4c7ae8f5f2292058a027cf65009e01844b482b31c69013e25d843b0786) (ReplayFast.packedGroup 6 0x73638982c51a1e1a7c0dc866b0c9a09dc63b8bcf0c464a8434a88890d26073420b83a30b4e166c1d289a31a923bbc25b8303102909de0dc82770b4e307a13bc5f31a1e19ac326822b082e1c6c15e87cd04ed0b1605d82c506961f643e490ef1ac50b1616282d38e26207a162c2c50bba1f24757809d11da112445d42c59096489a15cc64d2346305c01881df03b90ad61a5806885530a7413b42a3985e40a2150cf4b079a3d1a08dc11b166d0a4610b8a4c851f0ccc5d6428b8716385a142c27b009a1c3a109c21325f50a0e38389b907ba0f5c7b5427f86822562135c017232901b603681c504d509f6036826b0ae2207a135c26b0f4e09ac26f886a84d72454036c06d114907de3e8848680db01b427180ec80db01b414f84d909da01cc61d88cd067e0d045488995231611b4235869903ed01b626c826b063e09fc13e853900da462a13fc12704fb22bc27187a684d729641704247985e035c34a82970c4d09062e191171b0108fe500890f0392289a0ecc1d913c508f610b8b5284730ad41558a9a846f19fc976423388224492117c62320520a5c43342158282132c93a8648842700ac0128399026d08467c783f8841f06e434f8d0f01ad07de2e8809c83cf14dc19641d993be072448141b799ba091c6c041b58c7237d2031c06313e105ce31e81728367195498741718a5a05c20d8cb650cb106b60898b3e833f14345f7419b8ce2135a0cac087100906462388a2882e718dc3a4416b89721b520b2c2390571055616487330e760acc5f3412d98ae2dba076c07301cb0ccc019407381f22cac69c8073165203940aa80090259039607280f916562c9432981551a72002459188af01f22cac0398b29000e214c29c84fd02d6410448d40e581da03e459580e51a71042639082330e7503e669c879d00e62ca469c85db164a275c2168ab10bba2c8c32d8b0b021203e40e58aec80e701cc0c540ed964603b4003407380e605569278d3880e73094003815500e62c8a0aacd3900122cac0aa837d16161c1492441559a7200243ce8b2a825b175c591410b866200ca084d24907262c2c49b83e081f315ec39487810f16019c113924910662ac2074c8cb1b0d0396927800880e72a94437406f866e00ca036c8c1033500ce0728033178a0554563403393da038c5e3806d2522042c5e086530cea1ef43b087c50f221c443df875900664924449889502122ea428184830772137480984b507120e5407c81b500e601bc11f8241050208442138a8c80df2d1c096811500de059418f80e880e70ee410b85b9047e08f42db8285086601cc2c0906c8213038c0858bc10212038c5e3806d2522042c5e086530cea1efc3ac8897158e0d044aa869f0372343c06b8173032a2bf20b9c0e50be601b49248385071e376c5c6410b8bae0392076caa5115d00ce0198ac701da07cc08580e5154a02742ee8bc680672f1456380ed13da03940fb803314b9042e4868a5c80db22bc29c80e5000e214c552806c8213042c56340e581ca038c5e340e5977e0424563924f01c9055619f8a5d06822554019caa50065042e072815502162f120aacbc7168e085c0038d7905921ef4406836282172f1c16b8b4681c7038c0744109958e002407240ed91ae2b1a075c537132103a656380e586722dea071c9ed064a1e7407180e5175213fc9248ac701d22f040758b470dda0412075c34b01cb1e745d480e313da13fc9248ac701d2493407240e98bb222745df40e593da2d1c1928bc1042e00f43bd835c81c70c944f690370c162d1c5e08217007a03863bd82a081b7206c04e40ad887647ea03dcb851c6d019e41d806597a620d202ec5e923824a7a020d2f920a209d2007c64d0be633b41178817045e1fa402081b30bae019c00783370682017456587bf1af101763ac886b12262b141c7805c801f1fa4020809d0b4e003c0d985d700f608bc06d806509d603844bf8947071e195c82080ac81c3175c02087e9013a08bc03d81b3001e169c06d80650026386c390857f01c22404499892d124e0f941c782171ed90386020822f0fd2194c27586750666254c3df87590f7a116c8578d91071e250a032c22f0fd2010404e85a7001e175c03d80671ac219ac3d786930c4601941d98563108620fc37789070b5e03b41408305085e06ac48e89bb221212ac3fc40db876625d44c78989071a194c2bf83e520c217fc13485eb09b2460a056cbdf1335017e473818a8083003c2eb85dd0fd2010448e845c808317742eb8a9f001e0ee4020891d188501062ee85d7153e003c1dc8041123a265c29a850a808317742eb8a9f0afe003c1dc81b300820d045908b07162a0f9422d838f20c212042ff8dfe8083019c020405da15e010626c8574801f175c007806700ba15d427b83c71e7617cc02087e90792067c017801b2142207a02ed1fd0083019c13f8a24801f019c3f4800f08420fec2119144801f17742eb8041153e06cc03d80670fd2017431180db0aea003c0408a0900be210c07089070dde16bc056815502b608e414082171aba0d9c6a140e18bae43ac953920a80bf169c81f920b04d5003e03d805d0c46036c3f485f324ca01042eb85dd00ce158c7cb8dd31e3e3f1405683db001e3ef47b885a704720a047a488290072198a02ec0410366175c2ee80670fd217cc2b9862704fa017407080e300be)))) (q (q (q (ReplayFast.packedGroup 6 0x11e02389fb0cbe113c88d8a1c808f02d40f78d4503f615bc12a804717da237c8978bdb08922fda12ac65f089e446c3ce8c3283df197c56c844f223601ca05ac5910cbe07bc12e87ab04aa02d44b1425583de0ce432f87ab17ee113c12a425d83de197c3d58a6c83df095432f87ab1b5e197c3d58ad90b22113c03980b503dd095627f8b1f251e349a10ecb1f06662eea107cd2d1a51082e5b58c4b020a287a104c33f139507be19e893283d738ec12e825f1e61074602c873c839b197c4b741b78666136a0b7c6011b0904ee32f856a8253197c3164123986a2d840828a1681f3351457d40818d5e0fe203fc5350c7e191c3e3807f05c6082203fc46d0a6a46f42458aa680fb01f419c813b00fb03e4094867701f205bc091807d010201fc3158657039a210442b87d91df617fc29f81b70315073607c8657066621d4199812301f218ac0b7807d010201fc447889f0fb23bec2ff853f036f1dbc288416f81f206dc0b7865710820ccc43a41b781f204a4091850d032301b433d416f825219dc07c412983221efc0b7812883231efc0db81cd066606420e6c831067e21120dbcd4b0bf61dac03e8081265a13f40db8333110e45ec44741b780fa0204428917b10ad05be3cb917d02dd064619a882c8287113401940f981f2050a0b7cab7113d050e2f7884902770cc4422412991320ccc42f412391020ccc42440f981f21a8c09440f9824603e4094813b10ae0ccc447413ba51e13fc3ce813b0666050a09dc13b0eda1d943ad885510a211842a08dd109ba1f520a1c13b0eda1d943ad88871116116c2a08dd109ba22642ec8864827701f4040917b1f9e22fa07cc8eb01ca03e2091c123025321c419988a68247192c091826525021faa091c32f0c964a043f7411d95a60cc455f40c786660ce45b940af863e104a050c52d1fd901ae21883c480b700ac233864f00b613c49478d5f00d6157c2ae80a10d0e14e43348b71018e02bc2ec8ad7018233dc85c89bc815f213c33485e1015e47a434a86170b8631dc63f8269146209e2063c22f0bba02be65682748143357c4c88442812b315410b8b6c80d713c47f5866908ce06dc268814d2341016e035802b2062016c009406ba06218b202dc4f30cd200ac233864f1abe2dc40508689012a09e492081e500b604a4091826105d201ac0b7880a80b743f4327866909e6133c02d8c850b4217b42658160812b13cc6af80a1012a0b1c68a83e9099d0286334802b08ce193c34385fb198a321424c40959abe118c04184f30cd200ac233864f19ee09d404a81e511a601ac09d812302c101ae327803105d2317c8374059a17a09ea015c02b014201640358737077e19c4233864f03ca410c3a28c6910fd01ae8cd87370876193c93983c4805701ac01584f32062050402c867108ce193c8d0849902521a1c2a588c3032207bc0d2406b80561cdc27981410142443497d880f06e2069412a8030805713cc0a084670bfa11f488983a10a9601643388467092a134c035837124d6119c327802b0439028602c87db028213cc3be4059860e191402c80a10bf62364400873709e601242f283bf039a305a050d03100b20b9c172867108ce193c279847d099e126413086870d35016617382e500b20284041811c81430b9405080af0176031c08f8ee303a24502050c05905ca0b9c050811d83d600c2050c14305ca0b9c050811d101d050e0a180a105ce17ec28f81cd909e4c14209414380920b9438e80590415047623385370bfa047420e90430d750286327849100b213c424a81a105ca028434482e52469028635d85fd0399016617280a100b2016c02a8a6f041e1a1c27881a10399028623385fd0142050c02b86ba841f006c00a8467198a1a1c537887e83f34a3c40f41eb86e21cda0e6c4e50c59066e4d08aea828b07e454e402b8056009401681a5028a056c23982e7026e36cc2c64145833605143ef802d002e00ac012867125aa1b7421d92e283370b9c0158025005a11cc00b82670c9a05bc18b416381ca34e2024c1cd037219ac13b80931d820124080c55715564b6a024c093039a0b142eb869f1a1e06e42d3804913220e7c29e839d0d7901260248051a0ea01a2024c1cd058a024c2d3809d03723b0413b820f0bae1a7c687866b0c9a31dc07885dd0c46166c54f869523460af428f92a7009229148ca92b71be607ac28a931705fe01440b18100812709dc0e6819b06fe0bb4162809305ba19342ce91a30d3222aa0cdc09305ba09dc0e685f30cd6193442982a90c4e1674348819b0a7a119c1898cde8553024c42982c5039a09dc16e869f03722f3c94d9177057a39bc39b853c812719ac0dc82c5041e1a7c154809316ba01a2049c2c504ee19ac0a092db0372073416e83fb05da1a7c10782a90b3a0b5c04982b505710b5e16e866b0d3e0b141078d0f0bae0b5c13b814125b60aa48bb864d06063b1c8ca81570de10c0e2f982c50c4e1a7c48f42a98be606e45e78589012e0aa2176c5871e790b760e685dd05ba02741a58ae485bb17cc2d586451a1e175c0ee82d7845a484c4e342bda52e4b9c0bb4277858a175c0dc83c5005e006c2f988190b0e16ac1028991115a1a7c5e7820f0c4e39dc9208097103d0736162820f0bae17cc0dc81cd10320f148d8802f0036161c20b85ab013608120e6c2c5041e073404c809b1155) (ReplayFast.packedGroup 6 0xb242fd8e0d0c4e18441b18c3f0323061c7f7418d8c9a028427e81e9069a1f243e982c9001e17ec31385dd0d1a1a4428181870e76490410182010b3a0acc4ae80cd020605820c3d0ff20e64a9a0bcc7c90bae05ec3399187068a003c07681b105c219e43de872d069e0d3432682c90bf605e4313868d185e48140c380eb0197032c85641878592461c2fd86270d220d3432687d3013a08042d39073030e4904231890682f305e42a081ee82f305e456189d305f22ab20c3c34f0f921ae4617417b915a01420bcc28f161d05b61918cba81f306e407c41699aca085c525407d8df201f2028c5dd02f2003c02485d700a205a40bd866b130219340348efb0e5e09a42cd86490a26214a0b4cc79001e01242eb80db02d901463228169081a188c02841698cd6003c02485d70c9a191c06d8c3d1a1e064c0b48eaf032a1ac495241839a1e035c17d8cbf253105ee335800f0092175c06d8c3d1a1e193406280bf06a649846b086230ab60704244831d070e19140bd818300ae408a0c1c645001e1fd451a83a5013a497a0bdc07922a228d20bcc0db001e0124281416d8c9a05a60348d0f0cd6329477d87d9063e12248e8872e80af015c75340dd85d217b206dc5f3265a22aa037c997226601ba06aca23145e286c505818d096228aa068c0d101aa0d34309908a80430ce45208a391476008451b40b9a09a45dc23c401181b61c4c008833301720ce49278b728173004401a87bf066602e43ac844b0bae2e8c82b8bb081b7004492788388173037445580110666037406d80b90a6e14c401985d70dc9036e01a87bf0ed6107444688a1112222143f88ee5067a14fc77d88828173161406d820103e6004401a87bf0e4e238c2c2864d0cde30ac05c864881bb161406d85a5265902e632382d91cda127a008c0110b2a00d43e286ad0fb217fc089861f054e41d2008c0dd05a6161405c80db044605a4039816d0022207a0b6c44d146d00461009001185600420b4c22305a6207c179844b146d02e62eb80b90226051e227807281bb175c08940b9819e003c08980350f8a1ab405c907d0bfe187c1538d610a7e062c95d87bf0ed603741b1881e81bb0bcc1b18a691b5e370c6ce40b98696207c1798068806b064401a80b900561ffa05cc67b017200d40c340b98ba600d433b8653047502be2769248806b19ec26c80ae803b1a1c2c285ab0cce19348a9801d006a1a5434987d906b602e424b8491091a14c40af861d264d02e6066900f1006057a01ac6670d0e161400e809d0b56454c1dd85d90b8600d406e80cd0171037634385850b56454c2ec849701731ecc43d40358b0a1a1c2d5864d006a1aec264848d207d007633385850d0e206c06685ab0a6617645a1864d003a0d6c34a86970c2a02e419488ab04f20b1c64f80ca819b193414440b98d0e175c2ec87690a66161440d86670776193405c820d141a48840f8839b0e5d02e63438667168609e42a582c7028e032a00ec361069e0d2c8a9816902be140c00e8287189a22aa01ac0cd006a02e2066c5fb0c761a2432280710c82191c947842d092203342088b7104f10336807903f05d102e6320863b0c8e17945b8873a806b493c01a85fb0c8a01c4323863b1686037405c86150b7617642a586890c8209d406682c7189a23bc6298c9f0382154c9968197230902e62a586450c821a542ea86930dfe0d3c21d898a80fb01f405c412380fa1c92082c6e5006503be07783c2816b113c8b1406f830230e42d68a1b06960d3c3768b6702f605b45d9405da0864892026c58921fd011e113875710750006023800100d1011e023804d069e40a43118362809b011c02e8001103a05e402688d103da01bc0dc8325024607243c4875f107602d43cf8229141e04145ad40b5808e00040bc81ed00de192c49e83250c4a1a240dc865f103a3e3c2c88207251e060c99680b483070eec4d3853d04aa124c0c141ed864a011c06180bb17c907267108c4f152a1ea451041798cbe011c00089a900de02ec1928be480df326435882a280bb176c023404d8f3a1cba000c0470b22017400082c90f9209b43088613009a0d3c8c3400180ba237c848805d0002011c3258233008e01740e5804700ba07b446f88c900de0e4c2738179039221ca0bccf0f0cfe3c6a000c04700ba237c11b81790376034c12e81cb212208ac0008393119108ae2fb88df03962024115425d808e017446f823702f206ec05f85db0b2220643cf81370c5e45443d99090837706ec0de88b2846f164442c4179808e01742c880f90bee030c47f843b1f1e06e411b841722a2011c02e88df0b221e7c09b862f02f21ecc4c989890e0a267211bc64b056616cc117c269025f19fc37740f9809a17dc32f80c1048d01365e780d710b6026c097804d056d017612e80f9046e0984023825d0bee140439c85db045e189c2ff82651a5a2abc58d8aeb07220172132ca17144215dc3828531141d09862e4804684bb011c2e48d2d1a7211245754255933211244bc41c385660a12035c1b9264201ac0e140cb81962a2c12b41ef955e2c6c4ea82f9158903e67f58f9325ba13e405ac591074e011c2ed87fb0dde0acc64e8c09180a49e46074047808e0ce469f8047816a011c12e882f01f2197c22781ef2236095428e8a9284bb2a5c023c0b5008e2c7c6138bfb055a07ec3ce856f186d)) (q (ReplayFast.packedGroup 6 0x1c01980570186034c046405780ba001c007809d0046193401980571bca27a445585351459015e00380570a9e3cec455405780ba1614029809d0046193401980b280a70174003800f197e0d2c3ec811f00221eec1b140079156493c02e809d0b3a00cc02e809d209a45dc75780230c9a02e499680b3000e0d841b28d75069a0d3c0298edd18ee21e43d2805703c64b0c06880ef0ddd03460b384c704b502ce8bb80b2800f017404e91770066323c0038125199d001e019805d013a45dc647820503be03440cc92ab0152030c02e80db0bae33ec227800681b7017404e85a7209a0f144d781690b5d034602e809d209a08140ef85a702ae056c18485d703720f144d78169050502e6068805c816727a405c8e0e810319349968539167a16a42cf849f237e383a011c8ab00ba020404e8023001e199c32680330a6a3fd46898a0501fa47343478f3a810301740678023915619a402e808101b619ac333803306ae06043898a4b1aca001c6f68023031624a405983351586119456240b3947a28ec1f281d68047082419982db067e116c0118a6281030174455871306110176040924f001201741a780b314be32c44e881bd0c6a1a5a059c08100ba0d3c927800926422d8c1b182a7016600cc3db918702061c6450886790f7e1f143b586ad0bc2199c11286950a7e17fc30f89d8821f1abc1fe405da49e002402e8a5e81fb067492b81a081ab406404c88a880bb0354040867300ba0d8c8c38c4d11d203de76c869681ab02cc92780090102017406a80c301ee028c07e89cf00e6044c2268aee820709bc08840f781020d34927800900660c0429d853901ee0664081835b022220f41d783fd193a2e3c1998aee82071a1c920907304f503de0408033060214ec94b8745022103560408c4d187e025c07a808106ca00cc090815700ee044438781a08167020401990270166092479d8551189a30341b140b38102409c01987b701aa02cc1a688131e76026468c40b38ce602043db80d5016614d481383631842298206ac535204e0d3c1b18c21141902ce30390271e76154434880d7013208d2040d24f0101029e62682c70aa6314a050c6af07fd011634a8593187d00ce9278045001200cc3cd408180121e6a019c0330ab61564022924f0012020452f805d189902060198045249e0024297855906c60d941948c3f14be0cec04b815701e900ce04080a1008a3bec00480330c7e18d432886690cce01b433a87bf0f361e5c29791910fa60f8c19980a68067020405080b31df6002402286970d261e6c06a8e570065035695d8611139d00ce2978009008a4aec61f809706760454199803316922e3c32b82db0cee1efc39382ef089a07cc3998bcc816714b47f68253016502060508efb0012011443080810a5a3fb4059c6390c6a05c429086970d2630fc16390ad096622d2040cefb00120114559865710c24aec03980a10ce61e6c0408aff09d219d40598b0d0cd2222423791ed072e10e46ac845115e502ce3df875915fe415c57740818316028477d8009008a193c0f4873100b6044c1f1806d118e2cb4333841b010102860228efb0012297a022c0b3257619cc0228503008a1934286888919420d3c06a80a10a5a1c4c31485850fc1035633492e71cde04044ff85cd165d0286334864d0d5e22da022c64d0142143444480450aae2aac06a809d24aa132c59740d58e261312050c64d01aa4a0405992bb0c9a22ac05080f7066e040a084c0110bc9040e1a08ac11586040c55f40f78686018408483330066253c4a8838f01ed0426497893102070e3c09c40d58bf203462d2809c8167076c059852b132222aa059c4690c9a4a042d4874a814f2f345e488771795024e0ae88da809301bc059801300920344199800f02c6169c049827d014e175c48580350f7a1d842248b8b08be2e4434e8b8881a3003c03780490166004c01a81630f7a1d842d38093014e175c40f84fd01a2112457840d181a21a9c40f40d188922b9c7a184dd15d102ce2ee806f15c902c655d821713b9012602480a7954a029a024c5dd0bae01bc007809d0166012405881a909fa4a9c92f8c3d0a0619ac6878981045a032c3fa82cb217249843268269102a166c80782ff06ed032e2fd85bb05662512024c0b3001e0122059c5dd00de0c9c2fd85d71c0602742ee85d7001e00f4096925f007a2a7c10b844916b102c627285dd00de25ca053c06f103d016667b8e770032029c02c409b85661cca037c17b00de1774059406f80de193405081e90f921f4c164834d031a19a40c3873b24824a7410182010b3a0acc058821512c2067c0b092db021e05aa037c7c90592003c2fd80d100de016c14d809b1c1a06441b1409b8f9201bc14d805b001e19343e982c90bf614f4856809b00b2294a037c06f0bf6032c99685d706fa461c1a2817b036201b433a87bd02f21cb4521827f20562502037c5fb01964cb43e485d70592003c32687d306fa461c1a7817b0362042407580d101da2a7c31392050d1a1a446178e1b01b201bc27080d50206169c2dd849114e1040e3e485d70bf60b24313920502f6042400780ed0c9a1f4c1ab861b04b21624395825711c61674920810305664c7c48388430b5e46742a182810245032e0c9800f0c9a1f4c29e80d105921f242fd86270c22461c61f868d0195064e00780d10f92) (ReplayFast.packedGroup 6 0xe9c27289cd14ea339203fc64d0c96179c31185e3007e1a1431b86350d061c541b785d480fb1a1401f868301161934327807d074e1c5403f915307aa31ac12f8c6680fb022c01f86850d0601f40478715010201fa047c64d0c96193c046c01314e9020603e808b0d0a1a0c20f83cf07a20964342864d0c96193c53a84e50102097c674876718cd02063428d010ece31aa03fcce704be33fa03ecce504be33f2036c64d0c96081c09840618d0a1a0c1f9403f807e0f04030805d05820b1c31a8a6480c300fc030864d0c96081c03689cd19c60d6c32682070c9627346658a0d007e0f0434286351942037c0788c8101fa0eec43d8185197901b6327801280c300fc16683c1053500fe01f8061003e1e4a030c64b064e1934327820719c6014e00989cc807f00fc66482d4807f18ec01f8297052a077201fc2f1094619343c9801f253242d410382cf254a31dc06c8141109a014c62e8c6718ca318401f81190256069c2248e2b011d014e3c9801f254a4a6463b884d0282018485a82f10d0a014c1ef8cdb02b6068448c40538c9a081c85a84a30c9e014c6408cab07be0f6c3818ce919ca1b840ad83a70d82325420083f680a718e442692a52532193431a864b0c9e2734095805303ea316c092815b09a60f6c8638d1680c31934103864f19a631b467183db07aa04ac6848d0b03ea0e9c1b8809e80bb193432585e280af0564159821a809f0414020c33322fd004e0098041009e012602480328083013c0198aa5000e01040b18b83089a0132027c0330082001c027405389d602ba027c8e103c223846f588cf0d960e143d8804d818e0472020c0130066010433985351322179a020c013001600cc6878c91000626a40078535073e071c42c801f01ae344c04b82b68067001c0344013800e207a001c66b0016000c333865f0bc5000e009865f0006003c0d68aa30cbe003c0d682f30399004e00980cf0005004e00980030cbe00cc0c58aa105e625aa019c65f00064aec00986691256199c54f866b0ca200cc55d8b2115ee2cd44ee40338afe4aec0298a5105e62522009c0032576197c334892b0cce2a7c3358651067e2aec590818b0afe033c57b83e5048a2b42005c0070025000e335800b0006004a005c65f0082002c0d6813b0066012459940338bee197c4ee866b0cce2a7c0588abb1c0600f419382c91c2e062c2ff865c8017197c3358667153e01044ee8abb0016292415780330f5a05bc30f403393ba2a7c3c790bb0315002e32f804100e6002c2268af68017197c02086510066199c54f80730cd62aec3348b15160e002c0278b3280172b4416f84590af61b1c3198af7001618b2020c0e50082013432f844d0f45014e16d87a10f6a1e643c6887721761f92020c65f0ad60104027caa502510136026865f05490136020865f00920c3a020c0410cbe0ed2020c04d0082197c3338a9f0ffa013c22c8d34809f197c33488c4809b197c3358a328083197c4f940338cd2197c01986690cbe07da019c1b7090d007632389ff151e30a2008ce3b03d604d47224007809a004402e80071322000c29882f30b0a17ec33380cd01f6080c10080cf0c9a00cc020801d0b16204419987ec803b017402685850cce19340208649000e264400180fb168641cc00e80cf051a00cc1fd853104060044698820112ca0bcc2fd856306ae09445e181b5014e0d8c67b92750d22036498f89bb120e16bc421883f034e4674140807d039d0106003805d1322000c07d804d168641cc00e80cf051a00cc1fd864d0a62080c33380111a6208044b282f30b0a17ec06683bb0b5a158c037825906ae132c1748025014e058448e856d147e1f2c2d7844b120e1f744dd8843107e01848ce81ab020e059415d401180ba000c08f80108007000c02e80070082032a026c05d000e01bc60c40418006015c02e80071322080414e801d856643f4920400380ae493c02e8007009e01041ad801d0402080c00184d900da3e64163834f069a313464f80ad0999000e026805d0c9a013c020800700de00742fd800306b6015c92780330cf61efc3ac805302261f2c199871314ee043c5ca83851939014e22780ec809b01740278041000e01bc00e85fb00060d6c02b924f132200cc0758a0700b60eec3e588af089a018410d84930e45007602e8007008200742fd867300de1da200ec05d013a1c4c00382c7132201bc01988ef003a3062020c04f00ba001c4c885fb00820274743827b08220132020c041000e017403788af089e1f2a020c673249e01740038201009e17ec0208409069e0d3402b806f21fe3fbc06b80ad0bca1854663404f86c6017400389910ce6020403f805300ba001c02b803306c2056c34b80f70ac207042c4808d013a01c449a8587009d023602e800700de136433d87c50d5a015c019836102b61a5c07b8561037a0a9c34a85ff0bf6000c0cc81ae8103001c16382c100ae1a5434b805d249e17ec64f80290652152c1c585a70ddd01fe00382c100ae1a5434b80f7249e01744c8806f0c9a00cc2b080c50382058403f8b85010202743898411003a1862040c64d0b4246fc34c407f80ae493c02e80f70c9a28fc134405780ba001c03786671831014e2488502800f017400387131155008e21c80a0800f014c3f9800700ba0274011864d0066015c29888ab1a2601fc0f2808080af))) (q (q (ReplayFast.packedGroup 6 0x382003c0070bb60382003c0070bb601ba003c5db01c5000e02980230006016c003833f00bd001e011806f013a024a001d2bb0002008c01583e5038a02340518003013e1a4c29f85090eda1e14007800721923884019804c813f008c95d800100560f9400780070bfe183c89e80e50f321e1441a403383f600ca046c0230056003c0039061011a17fc44d408d805607cc2c892bb20c2494c00085ff013e34940468b0300b607f402f409fa0c217fc929802b0b2217dc04f808d1a8e090c8f2406f80de296a04dc06f0bee002c04d4007800e0eda072c007153d038e0038ae481c3001c2b540df800e18b2051c0071255024e003897280bf001c544405b800e2bda026c007160d01260038b96806b001c5ea4033800e2852015c00700bd004e099809280170acc87e81d080130ccc0824007801201240034009802600cc02d800b0056001e00380091bd500ae3398108801300ac0f980df17020a7c01a87bf0f0618c4004402b853e00d43df878300120e442cc4009809a002401a87bf0f0600ac08881f31c42028a026c02b0099037e015811081472adc5c9402b81be0a7c01a87bf014600ac0718333175e40c40708ba107264b1a071c0eb0056256c06f402b81be0d0414f80350f7e1e5c2be80330f0638840f9903b070a17c490e80a301c6253c015895081c70ccc06f40a381be0a7c01a87bf0f2e1e0c01980eb014615f481d8e2106720e140f985f10666001c4a540a381be0a7c01a87bf01c60a7c01a87bf0eb220ec05180df022a0ccc5d080e101ca2862075c34101bd028e06f833301be0a7c01a87bf014604540ea81fb0066004c01589eb01d6028c08a829f01be00d43df857d03aa00043de865508c203b2075c0df053e00d43df80a3022a03840ea40a3853e00d43df80df0f06028c0fd80eb01be028c0fd8013043227bc2be80df03f60a7c019802b13d6115c06f829f006a1ef432a80ed85d61aa2051c033053e00d43df80df0026255c29b80a30342028c29b87830bfa04540ea841f070a40ec07040eb870a40ec4f740e5870a4b1a071c1d5066603860fd89ee81bf001c14f80350f7e1e0c2da81f30f2e062c019857d20760e142f8881e81b713e40dc85f700b621640208bcf01f2070c47b40d985e6471c04e85e681ab17d402040d1891e23ea054c5c50151033e32f806681970a841e983d91e8901764d983d307b23daa011c501238e07e200dc019002e006c02a82e908f2017200fc01f0045031e00f86ae8173007c5ec406b803e01aa059c01f190902c600f843080f7007c03d40af803e4072056c01f147d02a600f8488814f007c5b840a5803e2af2050c01f2501027e00f8fda813b007c0e34097803e3fb2048c01f0625023e00f870c8117007c3fb407f803e31a2036c01f264d019e00f8b8480c3007c822405d803e192202ac0190036163a020c01f0d1100be296800080430acc3774001841e00840008061005e0df401fc449249100be017803f004200042248a1c805f0084000802f08922da201fc001071e11ec2008061005e0c941b2803f074e010416485db040e0384105881d1e6d010601080010892112c624403f8002018401785dd0bb2038401e821708963142010c061238e0082000c02103361c4c02a800100c100be010802f0e2601044d08061005e01042c8844b066600fa020c02100c200bc38985dd163e112c575402f808216b40108061041e1784867805d16322bac1c888350f121d7c0338afb202600ba033c05d00820184010820f0b5a17848678aeb09f61124076405d80c2008402085ad0bc2433c1998bb7171601745cd86a704110176030820f0082019c3ce8ba68083018402085db00b9010610e801f00420184107807f0102186c190834906ca09c4020806c8103007c4e8407f80c2186c107832100420d2403f80d5014901fe1078061064200841a4876306ca204c078857880fb01cc273848080db018422780e280c301b4030882e80db0cc419c8ac480c3001c5de405d96360ccc5dc4055976e0ccc58c4053803e129a01fcbb70bba2eea017c79d16110086010833319e900864a983411589007e3c9801f0d06189c307805c803f007c326864b0c46179a00fc64d0c96178c010864d0c6e18d4325864f0bce007c103802f0baa014c3268207007e192c079915305663f9c030801b01020f0c09f92990f6e2732017c64d0c96179c00f8295005e03cc0308741059e1edc18f806c805f1934103807f004300fc02a807d0d0a1934325864f0d06179c00f8207005e1c541d38081027e273408880210525020603e803f0c9a192c3278a7b15122a0454281b314f9015603e803f0c9a192c32783d510fa0f7c1d38d1d0802179c281861b003e188c2b182071a3e339c02a84290072024203ec64d04b2081c03e82590d0a1934325864f010203cc8a982b300c2321c53a83d909ca1d9c645408184b201f402a864d00ff192c327805380a6319a02ac03f0d0a19343278683005e0f541ed8c89190e1c541d3402f8c9a192c2f386230bc6193431b86350c9e0f541ed83df00fe21f42ea8055052a0eb485a802f1a160d6c926896480ff03c401f86850c96193c3418ffb1c3e105468b80a91682140c00d817e80fb01f401f86850c96193c2bb8c3d04c633a203ec25900fa022c03f826319c501fe325864f0d0a19340ad81a100fe) (ReplayFast.packedGroup 6 0x2c1b280031dba1e740204053802e0d840928878804b1064005808106ca000c5068361052e1c4c76e922118ee011c472879d0cbe02b401286ee80a30acc80a404980161a8c0398049000602d2025c44f0559012600580490d46051a024c00b009202048678d508093012c02480211041012e0058325009a10b4025404d8016008c0a3404b8016000c468811b00790126001800b0d4601cc227800b008e012494784d916262c1422c83931afa062a024c79d0015011e1be800a808b0f546c340438892112c54d404187921bba01ac44f13e900862ec800a800300bc000400b81be002c04080e0801700d419980210ac6000c005402181c20104010807280830ccc01ac0e1004201240018143006900e607b840a8067025c1d3403194ae0f547d58ef50a0e3e9a015c0030bc1002e039800b0359009e061840a8043036406f401f8a0a11e2000c52500010076293800080370fd400040198ab20002007c00312cd002e226805a8007002c001835700d2002c1ab80190d4e2382001c00f0bba002c1ab8019000e006c2fb92e90002116c0018deb04760e4c47e8dd08007000c085800a80374a8c005c00f003610b4005401b8032006c3538081003a0fc42fb80a10002238422d80070006002c00f8adf15a6019403e401f803e404c1838b76803f1d743c3833316fe0fbc5b9401d8bba37aa00dc00b085a01a200cc00b003202bc00f40198d0e00640288d0f0cd6001c00d89810042178c00e92610fb21a4c1a98027005602e41d380310c4e03cc0974031859e189a015c0030ac22e7c0648182804f1a1c001852b185a2e7c0c1401d8c4600643358021000e01442f1867f15b6006c4c08003106600ac05c83a7025e054c00e83530d22009c28b808a8057001c00c80510bc620cc31186110cd6008433f8adb040e006c4c08d0f000614f405483bb027a05b42b08027045e03a4208862f031207d2013c207210a015c008892103ea299a010c00700320144335928d0bc5007e3ec881e803b343c003867f100d006e003801900a20c1c2f14019801622b440f400d93f20a4a005c00f0cbe0064001801d0016001c2ee800d003626d43fd8fe7004a08ba00cc00f0cbe001c27c806b003a1774110801f01b601a2006c01d001e197c2ee8007001a13c4823846700d608840f3801923420534269801f816249aa00cc2130166443402a80dc801b003c96e800f09fe003c32f800b0006009c75081bf0376068c06288b3173e40a400f85ff000e1fec00e80010bba491c127862300320e148a880670426278400682bf10c6125c03d812701a2069402180a7011e074c12c893914e2076411f82f5004235346ab821f1aa9009e0078053003a0d5400585dd004e11b42358c93252e00648a880d10019006600387fb0bba3a440e5826908c6055c03c8fe712be128406580190d0e1aec0fa4027801e014c00387fb004e12740ab8268804f003c32f801d00a60d542ee91510426324c00681cb00f500860738039218a1acc35a870103fe0ec46a383e700c50076007928f09fe003c32f928f0bba007433f80270186034c7c781b9226a10ec0158021082d00ae8a8806711f604dc0a44027801e197c358801d251e19fc022862306c9009603383ac803b007449e800e803b003c2ee83a7000e1ac4005800305920b3414d87fb064a18948779029069e010429e86ef05663f9c025826a8017003c05c80250016197c2ee8007004e1fec0198207003a02fc46e81bb0ab60e9c47b852301960acc7f3804b0a5e013200ec00f0cbe00cc947824f0d02001c05c8025004e1fec005802b0bba011c814803100ba007447b8c2f0c46016202ed0cd02f9016610382b300ee05440598acd019601740a5829305ea0d1c12580ff14a900c6007865f0066011c814800b0bba081c947824f000e02e401280270ff600ac23b847508d2498c00e88f7006201dc6174047801e197c019928f0442002c2ee8207049e001c05c8025004e1fec01585df0fe60d541238687008e11a42428aa9074e23dc06582b30096420c026c18f03e9011e292808b05fa05d447b82b31fce012c43c4033801e197c00585df008e013481487f300662d748f44033801e19fc026902900a600cc1b283548067001c007865f0172009401385dd074e002c10388d10cfe01343f98d81008e1fec01585df048e1a1c02c848515521bbc159804b210600ca02cc52501161d9c377405389fe003a026c04d0a5602ba026c00b001e1774003865f017200940138207074e1fec01586230cfe04bc46882b3007a004464e89b705222a0a023c007001e197c05c8025004e1fec005802b0bbe177406280bf11ba06ec2ad8c53074e149c291852f049e19fc10380ab155204bc025803392be327401940279112011c08040258cbe031c108401d801e177405c83a70cbe001c0138015004a02ec77382e9014a3f9c117400b81720074007865f000e0134023800a803b003c32f85dd000e1a9c234852b11ba022c9758521003a3352023c0b124d1002e00785dd074e17dc023800b045d01362fb800f1c2e189c1618866808f003c2ee83a70056448c159822e8057003c32f80a715b617dc01588b30a26442a019c975121225f44a18977008e25fa015c0b9001e197c0538adb053a09342e488670d22473c1aa85f708ea0844291852f0c460162007c0e300de)) (q (ReplayFast.packedGroup 6 0x1343e540098b2200aa002c00900f6112c02e400180c6008c0008003009d00060638003000a029c00a800d029e00ac4128001018a010a000c01301ba2174006800f0002004400d400f800a43a4188809e80030014049800d037e005400980dd026e21741d3800f0046029c03f8c710c8e0c3400080a1097e00e2008c017001b004c06e885d000a003404f90e906290036053804100320374009811710ba45cc00680a31cee00445f580688023004c00280dd10ba028c87486f100220dcc00a801c8023006400a80dd0026328c14c801c801b004c00c917301ba008c002835300ea045c01583a701261a44205806d005e0dd400882990066003402280728033004c06e8137000a024c05380a5004215743b8843f003200ac012807500da0dd400f4025802603740619151000602fc08b8005004a0292010c00321ee028a00ac01301ba04dc1d380cf007605da008c01301ba0e9c040800f00060014053882500ca035c04c80f502b20682007c013014e0054014800f008e0eb2007c00f0106021c0428013000600140498c23083a17e42d380cd0a764904029801104361f9a007c0c90052005400980a7101e0ea401080ab001d004e01180030026020c04486a5193a22c422788b8802700140308351014e010400980b50b96032c1de802d06f616f40488ba5004220f401380a7008e008c00182b3018a476c0af89f701321b9a013c0a70082004c7fd80230006105c027401380261bba012c3110037476c0244013800a029c001815302b20acc03580130042019c00d80bd009609cc008803d001a00c200dc0a7008e008c001804b007d004e0538153000a01841a980410046000c0158173056601ac01280a3003601e401380128037029c02380230006001404980710b562b6c02b4013804a028c15980a70046056402a81530082000c00280931406004c18c8383003604340288034804b029c0a9800502e6000c015806106a2024c03e831905ca00940618618804b0acc0118079004901f600191d90c3101860538041000a024c04f8a2500fa1bbc0a980ad016e018405c407d814e010404f8a25000a171418a81530ddd01d6002807502e5015602a8e9c80eb16fc0024073814e011c37781171e7100fe139803e80d702a405782970159019e0028093014e20f400940578bf200fa025c0050126426c18c86ff062900f600282f11d9a3a74726916d1e1d00d670880d280630f3479c4025814e011c00585ab00e227042fc90ff007d0076018801c802f054c0534009889e112403a4005800a005c0038037013602cc01080730012020406c844b23010026032820702320024798823900b9002603282070232002479840058092009400b80370136029c0238007089e00d401080050102019406d8f3106721c5a01ac007061500160028206804b029c01a8047004900d600b80350092029c020807d000e1364010844f00d60e4c0fd8056807702040344035802e001c2278066802f026c01d80350016029c00b8047074d005e00b80a7012e1bbc0588041078d00d601a80bb007900ee04d8037002e012c01d80b30056020405d8065007a025400491db1b52169c1ed8f8c809700dc29d80d4807700dc29d8017005602ec04080d100ca012c8ed85a7256a1bba00bc0a7013600dc0ac80030566005c0608231007a02f401ac03b01be00d4227823d1825037e1568c1b042e2d5a01dc449089602541564017856606640678fe7002e0acc01d403f807e004406f403b8076066206fca7f089e2a1a06ec047014d026e04d80a681b715240a24043833200da01fc4490896010c01f805d055a0aac7c640d98672017201fc38f007d034e49d8449089e260a029c80900a623ea068c5f50bf21782004c00905610036004800c8017177400540cf8376002a066c0092445032e120800a818f002416940c5801231fa05fc0091389003e007800a8177234400540b9929a002a05ac7fb001501a60048068816700244fe40af80120bda056c6eb001502ae616800a8153002497b40a79fd6002a052d0b70015028e6c0800a814322cc005409fa052002a04dc5010015025e33e800a81271994005408f80122ffa046c00912d9022e0048b7280fb00245bb407b80122f7203bc00917c101d60048be280df00244b8406b8012300a033c00915c5019600482d080c719fc005405f801229ca02ec0091801016e004894a80b300245be40498012279a023c4ff0015008e011800a808313e400540378012207a012c8e10013002c19280090092290c00580250bba0102012c037004a00242f0804700b6248c0244047804a178494e8206806f00940048049008e0d5c0fd85e100b2186c02e82070e8a045c04d82c90c423a746db89c31f1a00dc03a803c80bb002c02481fb00b200943ce8f3722963ce41ea8d8722a60d9202cc00b251e0e141c8839300b201740ac82b302a63bf47458e2f0fc63aea02ec3db1b0d016e012815480b300942f08207107a026c14586ee80ab0f3474f4025804a015202bc7c12021015600585db00121f2a029c59b0199010600487cb004b113c00580230092228c004c003004a010406c8009009101061b08365052e000c825800b004a0d9400180471dba01041d3802b0cc21e7492780ad0ddd0106001836106ca378402080250832011c02983a9019e002a020c00b0bb2) (q (ReplayFast.packedGroup 2 0x22a000c44b000600140038001068246f403740078012000c003800b013a0cfc02f400b8012000c1a0808c800b0024002800b0892001c03b400b8012001c0474009801a002c004800306660162005c00d00d200dc0058aa505e60012006c339000500262d68008800701a40018023001a02048bf400d8006) (ReplayFast.packedGroup 0 0x60ce400080690102000c1a0833300b5000600080030666)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29983 : (runProg 6 (evenMask 217) (s29983,get4 s29983 0) p29983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h76 h80 h84 h90 h93 h100 h104 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29983 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z5123 u84 84) u117 117),Z897,Z897⟩,⟨Z1924,Z5635,Z1924,Z1924⟩,⟨Z2826,Z6905,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6046,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3120 u128 128),(R Z7073 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4905 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5377 u90 90),Z1369,Z1369⟩,⟨(R u76 Z2287 76),Z6478,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3489,(R (R Z7413 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z652,(R Z5008 u117 117),Z652,Z652⟩,⟨(R u65 Z1704 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R Z6790 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3775,Z7639,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4163 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5168 u84 84) u117 117),Z940,Z940⟩,⟨Z1977,Z5754,Z1977,Z1977⟩,⟨(R u116 Z2905 116),(R Z6934 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z292,(R (R Z4408 u93 93) u117 117),Z292,Z292⟩,⟨(R u71 Z1172 71),(R Z5308 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z3321,Z7138,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z467 76),Z4930,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1427,(R Z5395 u90 90),Z1427,Z1427⟩,⟨(R Z2344 u125 125),Z6713,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3546,(R Z7470 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5036,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1756,(R (R Z5547 u93 93) u117 117),Z1756,Z1756⟩,⟨Z2596,Z6815,Z2596,Z2596⟩,⟨Z3818,(R Z7741 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4255 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5202 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2024 u104 104),Z5809,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2957 121),Z6978,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4562,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5330 u90 90) u93 93),Z1210,Z1210⟩,⟨Z2223,Z6246,Z2223,Z2223⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z529 76),(R Z4952 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5418 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2402,Z6740,Z2402,Z2402⟩,⟨Z3661,(R Z7530 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R Z5068 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1808,(R Z5567 u93 93),Z1808,Z1808⟩,⟨(R u116 Z2644 116),(R Z6847 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3860,Z7800,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4292 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5230 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z7021,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4651,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u57 Z1250 57),(R (R Z5348 u90 90) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u36 Z2247 36),Z6350,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3424,(R Z7294 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4980,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5473,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2449,Z6761,Z2449,Z2449⟩,⟨Z3716,(R Z7591 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z843 65),(R Z5093 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5603,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6885,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4127 u84 84) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R Z5145 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5717,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2849 u63 63),Z6911,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6074,Z2164,Z2164⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7078 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4910 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,(R Z5382 u90 90),Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6538 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,(R Z7433 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨(R u36 Z1714 36),(R Z5533 u93 93),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2542 121),Z6797,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3782,Z7674,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4183 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R Z5175 u84 84),Z961,Z961⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5766,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2939 57),(R Z6939 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,(R Z4416 u93 93),Z296,Z296⟩,⟨Z1191,(R Z5316 u90 90),Z1191,Z1191⟩,⟨Z2204,(R Z6174 u80 80),Z2204,Z2204⟩,⟨Z3327,Z7154,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4938 u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u30 Z1450 30),(R Z5400 u90 90),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2377 126),Z6718,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3568,Z7494,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),(R Z5552 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2605,(R Z6829 u28 28),Z2605,Z2605⟩,⟨Z3825,(R Z7750 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4263 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5206 u90 90),Z1046,Z1046⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5820,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6988,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4578,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R (R Z5334 u90 90) u93 93),Z1223,Z1223⟩,⟨Z2232,Z6278,Z2232,Z2232⟩,⟨Z3380,Z7244,Z3380,Z3380⟩⟩,⟨⟨Z545,Z4964,Z545,Z545⟩,⟨Z1585,(R Z5425 u93 93),Z1585,Z1585⟩,⟨(R Z2426 u63 63),Z6745,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3672,Z7546,Z3672,Z3672⟩⟩,⟨⟨Z774,(R (R Z5073 u84 84) u90 90),Z774,Z774⟩,⟨(R Z1816 u100 100),(R Z5572 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2648 116),Z6856,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3864,Z7827,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4298 u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5237,Z1105,Z1105⟩,⟨(R u121 Z2115 121),Z5978,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7055,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4666,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5364 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2254,Z6386,Z2254,Z2254⟩,⟨Z3430,(R Z7299 u80 80),Z3430,Z3430⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4984,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1666 1),Z5481,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u40 Z2472 40),(R Z6769 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3733,Z7598,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5104 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5611,Z1893,Z1893⟩,⟨Z2735,Z6889,Z2735,Z2735⟩,(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4136 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z921,(R Z5150 u84 84),Z921,Z921⟩,⟨Z1968,(R Z5728 u117 117),Z1968,Z1968⟩,⟨(R u127 Z2859 127),(R Z6922 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z270,(R Z4392 u93 93),Z270,Z270⟩,⟨(R u7 Z1149 7),Z5278,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2173,Z6106,Z2173,Z2173⟩,⟨(R u127 Z3257 127),Z7100,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4919 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5386 u90 90) u117 117),Z1384,Z1384⟩,⟨(R Z2321 u61 61),Z6598,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3512,(R (R Z7446 u28 28) u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u30 Z669 30),Z5018,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1724 36),(R Z5537 u93 93),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2560,Z6803,Z2560,Z2560⟩,⟨Z3789,(R Z7693 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4199 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u84 84),(R Z5193 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6952,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4528,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R Z5320 u90 90),Z1197,Z1197⟩,⟨Z2210,(R Z6194 u28 28),Z2210,Z2210⟩,⟨Z3339,Z7181,Z3339,Z3339⟩⟩,⟨⟨(R Z515 u12 12),(R Z4943 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5405 u90 90),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R Z7512 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z720 7),(R Z5058 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),(R Z5556 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2632,Z6836,Z2632,Z2632⟩,⟨Z3830,(R Z7763 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4275 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),Z5220,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5829,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z3018,(R Z6995 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),Z4602,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5338 u90 90) u93 93),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2238,(R Z6306 u80 80),Z2238,Z2238⟩,⟨Z3386,Z7258,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z580 76),(R Z4970 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u127 Z1597 127),Z5456,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),Z6750,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3692,(R Z7568 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z5078 u84 84) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1822 36),(R Z5579 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2658,Z6862,Z2658,Z2658⟩,Z3881⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4307 u90 90),(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3060 121),Z7060,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4682,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5368 u90 90),Z1341,Z1341⟩,⟨Z2271,(R Z6410 u28 28),Z2271,Z2271⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z621,Z4988,Z621,Z621⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6780 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3739,Z7612,Z3739,Z3739⟩⟩,⟨⟨Z859,(R (R Z5112 u84 84) u93 93),Z859,Z859⟩,⟨Z1898,Z5619,Z1898,Z1898⟩,⟨(R (R Z2744 u54 54) u61 61),Z6893,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4150 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R Z5158 u84 84),Z930,Z930⟩,⟨(R Z1973 u104 104),Z5741,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2874 u117 117),Z6926,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z288,(R Z4399 u93 93),Z288,Z288⟩,⟨(R u71 Z1165 71),Z5292,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2183,Z6122,Z2183,Z2183⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7121,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z460,Z4924,Z460,Z460⟩,⟨Z1391,(R Z5391 u90 90),Z1391,Z1391⟩,⟨Z2330,Z6618,Z2330,Z2330⟩,⟨Z3524,(R Z7461 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5029,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1743,(R Z5542 u93 93),Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6810,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3805,Z7715,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4231,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R Z5198 u90 90),Z976,Z976⟩,⟨(R u71 Z2019 71),Z5794,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z6971,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4544,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5324 u90 90),Z1203,Z1203⟩,⟨Z2217,Z6218,Z2217,Z2217⟩,⟨Z3355,Z7204,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z522 76),(R Z4947 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5410 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u126 Z2393 126),Z6735,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3647,(R Z7524 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z742 71),(R Z5063 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1773 36),(R Z5561 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2638 u52 52),(R Z6841 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3840,Z7776,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4284 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z5226 u93 93),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z5850,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4627,Z334,Z334⟩,⟨Z1235,(R Z5344 u90 90),Z1235,Z1235⟩,⟨Z2242,(R Z6322 u80 80),Z2242,Z2242⟩,⟨Z3413,Z7272,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z587 76),(R Z4974 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,Z5462,Z1614,Z1614⟩,⟨(R u127 Z2441 127),(R Z6754 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3708,Z7584,Z3708,Z3708⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5599,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u116 Z2694 116),Z6868,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3935⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4342,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1127 u94 94),Z5245,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2131,Z6026,Z2131,Z2131⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7068 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4704,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R Z5373 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2278 76),Z6446,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3472,Z7380,Z3472,Z3472⟩⟩,⟨⟨Z647,Z5004,Z647,Z647⟩,⟨(R u65 Z1698 65),(R Z5513 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z6785 u80 80),Z2507,Z2507⟩,⟨Z3757,Z7627,Z3757,Z3757⟩⟩,⟨⟨Z877,(R Z5118 u84 84),Z877,Z877⟩,⟨(R Z1920 u117 117),Z5626,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2815 126),Z6898,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4123 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5138 u84 84),Z909,Z909⟩,⟨(R u40 Z1925 40),Z5640,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2829,Z6906,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5263,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6050,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),(R Z7074 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4906 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R (R Z5378 u90 90) u117 117),Z1372,Z1372⟩,⟨(R Z2289 u100 100),Z6490,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3498,(R Z7416 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z653,Z5009,Z653,Z653⟩,⟨Z1706,(R Z5518 u93 93),Z1706,Z1706⟩,⟨(R u57 Z2525 57),(R Z6792 u80 80),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3776,Z7667,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4172 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z5170 u84 84),Z941,Z941⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5755,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u116 Z2911 116),(R (R Z6936 u28 28) u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z293,(R Z4411 u93 93),Z293,Z293⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2189,Z6146,Z2189,Z2189⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z470 76),Z4931,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1430 76),(R Z5397 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2345 u125 125),Z6714,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3547,(R Z7471 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z705,Z5037,Z705,Z705⟩,⟨Z1757,(R Z5548 u93 93),Z1757,Z1757⟩,⟨(R u116 Z2598 116),Z6817,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3822,(R Z7742 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4256 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R Z5203 u90 90),Z1023,Z1023⟩,⟨(R u40 (R u36 Z2031 36) 40),(R Z5812 u117 117),(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u121 Z2961 121),Z6981,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4564,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R (R Z5331 u90 90) u93 93),Z1212,Z1212⟩,⟨Z2224,(R Z6254 u28 28),Z2224,Z2224⟩,⟨Z3375,Z7227,Z3375,Z3375⟩⟩,⟨⟨Z531,Z4955,Z531,Z531⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5420 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2408,Z6741,Z2408,Z2408⟩,⟨Z3663,Z7532,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1813 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2645 116),Z6848,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3861,Z7802,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4294 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1093 30),(R (R Z5231 u93 93) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2097 57),Z5966,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3047 121),Z7037,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4654,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1251 57),(R Z5349 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2248,(R Z6362 u28 28),Z2248,Z2248⟩,⟨Z3425,(R Z7295 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4981,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5475,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2454,Z6763,Z2454,Z2454⟩,⟨Z3718,(R Z7593 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z845 65),(R Z5095 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1871,Z5605,Z1871,Z1871⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6886 u80 80),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4128 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5146 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1955,Z5723,Z1955,Z1955⟩,⟨(R Z2850 u63 63),Z6918,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z247,(R Z4387 u93 93),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5268,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,Z6086,Z2166,Z2166⟩,⟨(R u127 Z3254 127),(R Z7085 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4914 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,(R Z5383 u90 90),Z1378,Z1378⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6542 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,(R Z7437 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u30 Z658 30),Z5014,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u36 Z1715 36),(R Z5534 u93 93),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2547 121),Z6798,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,Z7684,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),(R Z5176 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6940 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,Z4442,Z297,Z297⟩,⟨Z1193,(R Z5317 u90 90),Z1193,Z1193⟩,⟨Z2207,Z6178,Z2207,Z2207⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),(R Z4939 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u30 Z1455 30),(R Z5401 u90 90),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,Z7497,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z5052 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),(R Z5553 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2611,Z6831,Z2611,Z2611⟩,⟨Z3827,(R Z7751 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4264 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,(R Z5208 u93 93),Z1049,Z1049⟩,⟨(R u40 (R u36 Z2042 36) 40),Z5823,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6991,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4594,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R (R Z5335 u90 90) u93 93),Z1224,Z1224⟩,⟨Z2233,(R Z6294 u80 80),Z2233,Z2233⟩,⟨Z3382,Z7247,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z574 76),(R Z4966 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u127 Z1586 127),(R Z5428 u93 93),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2428,Z6747,Z2428,Z2428⟩,⟨Z3677,Z7548,Z3677,Z3677⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1817,(R (R Z5573 u93 93) u117 117),Z1817,Z1817⟩,⟨(R u116 Z2649 116),Z6857,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4299 u90 90) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5238,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7056,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4667,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u30 Z1293 30),(R Z5365 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u36 Z2256 36),Z6390,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3441,(R Z7300 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z599,Z4985,Z599,Z599⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6771,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3735,Z7605,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5106 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5614,Z1894,Z1894⟩,⟨(R (R Z2740 u54 54) u61 61),Z6890,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4138 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R Z5151 u84 84),Z922,Z922⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨(R u127 Z2860 127),Z6923,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z284,(R Z4393 u93 93),Z284,Z284⟩,⟨(R u71 Z1158 71),Z5285,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,(R Z6110 u80 80),Z2175,Z2175⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7107,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z436,(R Z4921 u90 90),Z436,Z436⟩,⟨Z1386,(R Z5387 u90 90),Z1386,Z1386⟩,⟨Z2322,Z6602,Z2322,Z2322⟩,⟨Z3517,(R (R Z7449 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z683,Z5021,Z683,Z683⟩,⟨(R u36 Z1726 36),(R (R Z5538 u93 93) u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6807,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3792,Z7698,Z3792,Z3792⟩⟩⟩,⟨⟨⟨Z35,(R Z4200 u93 93),Z35,Z35⟩,⟨Z969,(R (R Z5194 u90 90) u93 93),Z969,Z969⟩,⟨(R u7 Z1997 7),Z5789,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6955,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4531,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1198,(R Z5321 u90 90),Z1198,Z1198⟩,⟨Z2212,Z6198,Z2212,Z2212⟩,⟨Z3351,Z7184,Z3351,Z3351⟩⟩,⟨⟨(R Z518 u12 12),(R Z4944 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5406 u90 90),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 Z2388 126),Z6731,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,Z7515,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5059 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z5557 u93 93),Z1765,Z1765⟩,⟨Z2633,Z6838,Z2633,Z2633⟩,⟨Z3833,(R Z7765 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4276 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5841,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u57 Z3020 57),(R Z6997 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4610,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R Z5341 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2239,(R (R Z6310 u28 28) u80 80),Z2239,Z2239⟩,⟨Z3388,Z7265,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z581 76),(R Z4971 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u127 Z1598 127),Z5457,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),Z6751,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3694,Z7571,Z3694,Z3694⟩⟩,⟨⟨Z811,(R (R Z5079 u84 84) u90 90),Z811,Z811⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5582 u93 93) u117 117),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨Z2659,Z6863,Z2659,Z2659⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4308 u90 90),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1123 u94 94),Z5242,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,Z7061,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4694 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,(R (R Z5369 u90 90) u117 117),Z1355,Z1355⟩,⟨(R u76 Z2272 76),Z6418,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩,⟨⟨Z625,Z4989,Z625,Z625⟩,⟨(R u65 Z1692 65),(R Z5510 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6782 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3750,Z7614,Z3750,Z3750⟩⟩,⟨⟨Z864,(R (R Z5113 u84 84) u93 93),Z864,Z864⟩,⟨Z1899,Z5622,Z1899,Z1899⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4154 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R Z5163 u84 84),Z932,Z932⟩,⟨(R Z1974 u104 104),Z5744,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,Z6928,Z2878,Z2878⟩⟩,⟨⟨Z289,(R Z4400 u93 93),Z289,Z289⟩,⟨(R u71 Z1167 71),Z5295,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2185,(R Z6130 u28 28),Z2185,Z2185⟩,⟨Z3317,Z7127,Z3317,Z3317⟩⟩,⟨⟨(R Z461 u12 12),Z4926,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1392,(R Z5392 u90 90),Z1392,Z1392⟩,⟨Z2334,Z6626,Z2334,Z2334⟩,⟨Z3525,(R Z7464 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5031,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1744,(R Z5543 u93 93),Z1744,Z1744⟩,⟨(R u116 Z2589 116),Z6811,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3806,Z7717,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4239 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R Z5199 u90 90),Z982,Z982⟩,⟨(R u71 Z2021 71),Z5796,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),(R Z6972 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4548,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1205,(R Z5325 u90 90),Z1205,Z1205⟩,⟨Z2220,(R Z6234 u80 80),Z2220,Z2220⟩,⟨Z3357,(R Z7205 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4948 u90 90) u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5412 u90 90) u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u126 Z2394 126),Z6737,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3651,(R Z7525 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z745 71),(R Z5064 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R Z5563 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2640 116),(R Z6842 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3854,Z7778,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4286 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨(R u57 Z2089 57),(R Z5857 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z7012,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4630,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R Z5345 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z6334 u80 80),Z2243,Z2243⟩,⟨Z3415,Z7274,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4975 u93 93) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1637,Z5465,Z1637,Z1637⟩,⟨(R u127 Z2443 127),Z6756,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3710,(R Z7588 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5085 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u40 (R u36 Z1831 36) 40),Z5600,(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u116 Z2697 116),Z6878,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4346,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z5258,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7069 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4710 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5374 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,(R Z6454 u28 28),Z2280,Z2280⟩,⟨Z3473,Z7384,Z3473,Z3473⟩⟩,⟨⟨(R Z649 u93 93),Z5005,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1700 65),(R Z5514 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6786 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3760,(R Z7633 u28 28),Z3760,Z3760⟩⟩,⟨⟨Z879,(R Z5119 u84 84),Z879,Z879⟩,⟨(R Z1921 u117 117),Z5629,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2816 126),Z6900,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4124 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5141 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 Z1928 40),Z5709,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2846 u63 63),Z6909,(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5264 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2160 u58 58),(R Z6062 u28 28),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),(R Z7075 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4907 u84 84) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,(R Z5379 u90 90),Z1373,Z1373⟩,⟨Z2295,Z6502,Z2295,Z2295⟩,⟨Z3500,(R Z7423 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨Z1712,(R Z5519 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6793,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3778,Z7669,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4176 u84 84) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5172 u84 84),Z943,Z943⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5759,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u116 Z2917 116),(R Z6937 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z294,(R Z4412 u93 93),Z294,Z294⟩,⟨(R u71 Z1175 71),(R (R Z5313 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z6154,Z2196,Z2196⟩,⟨Z3324,Z7148,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z477 76),Z4935,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u76 Z1439 76),(R Z5398 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2346 u125 125),Z6715,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3550,(R Z7473 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z5039,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,(R Z5549 u93 93),Z1758,Z1758⟩,⟨(R u116 Z2599 116),Z6821,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3823,(R Z7744 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4259 u90 90) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R (R Z5204 u90 90) u117 117),Z1032,Z1032⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5818,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u121 Z2962 121),(R Z6982 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4566,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R (R Z5332 u90 90) u93 93),Z1217,Z1217⟩,⟨Z2226,Z6258,Z2226,Z2226⟩,⟨Z3376,Z7237,Z3376,Z3376⟩⟩,⟨⟨Z535,Z4959,Z535,Z535⟩,⟨Z1553,(R Z5421 u93 93),Z1553,Z1553⟩,⟨Z2423,Z6742,Z2423,Z2423⟩,⟨Z3665,Z7539,Z3665,Z3665⟩⟩,⟨⟨(R Z754 u80 80),(R Z5070 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1814 u100 100),(R Z5569 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2646 116),Z6849,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3862,Z7820,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4295 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1099 u54 54),(R Z5232 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u57 Z2099 57),(R Z5970 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3048 121),Z7046,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4658 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5350 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2250 36),Z6370,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3427,(R (R Z7297 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z596 76),Z4982,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5476,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u40 Z2459 40),(R Z6764 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3719,(R Z7594 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z847 65),(R Z5096 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1879,Z5608,Z1879,Z1879⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6887,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5148 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1956,Z5725,Z1956,Z1956⟩,⟨(R Z2851 u63 63),Z6919,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z268,(R Z4388 u93 93),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5270,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2167,Z6098,Z2167,Z2167⟩,⟨(R u127 Z3255 127),Z7088,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4915 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,(R Z5384 u90 90),Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,(R Z7443 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1720,(R Z5535 u93 93),Z1720,Z1720⟩,⟨(R u121 Z2548 121),Z6799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R Z7689 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4191 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5181 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6942 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,Z4524,Z298,Z298⟩,⟨Z1194,(R Z5318 u90 90),Z1194,Z1194⟩,⟨Z2208,Z6182,Z2208,Z2208⟩,⟨Z3335,Z7157,Z3335,Z3335⟩⟩,⟨⟨Z493,(R Z4941 u90 90),Z493,Z493⟩,⟨Z1461,(R Z5403 u90 90),Z1461,Z1461⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,(R Z7502 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),Z5054,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),(R Z5554 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,Z6832,Z2613,Z2613⟩,⟨Z3828,(R Z7753 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4271 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1050,Z5211,Z1050,Z1050⟩,⟨(R u40 Z2044 40),Z5825,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6993 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4596,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1228,Z1228⟩,⟨Z2236,(R Z6298 u80 80),Z2236,Z2236⟩,⟨Z3384,(R Z7249 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z575 76),(R Z4968 u93 93),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u127 Z1588 127),(R Z5429 u93 93),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 Z2430 127),Z6748,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3689,Z7549,Z3689,Z3689⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5075 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5574 u93 93),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2651,Z6859,Z2651,Z2651⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4300 u90 90) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1109,Z5239,Z1109,Z1109⟩,⟨(R u121 Z2119 121),(R Z5990 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3058 121),(R Z7058 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4668,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u30 Z1305 30),(R Z5366 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2259 36),Z6398,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3443,(R Z7301 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z609,Z4986,Z609,Z609⟩,⟨(R u1 Z1674 1),Z5491,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2481,Z6772,Z2481,Z2481⟩,⟨Z3737,Z7606,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5108 u84 84) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5617,Z1895,Z1895⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4146 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R Z5155 u84 84),Z924,Z924⟩,⟨(R Z1971 u104 104),Z5736,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2868 127),Z6924,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z285,(R Z4395 u93 93),Z285,Z285⟩,⟨(R u71 Z1161 71),(R Z5288 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z6114,Z2177,Z2177⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7111,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨Z1388,(R Z5388 u90 90),Z1388,Z1388⟩,⟨Z2323,Z6606,Z2323,Z2323⟩,⟨Z3519,(R Z7453 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z687,Z5022,Z687,Z687⟩,⟨(R u36 Z1727 36),(R Z5539 u93 93),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,Z7705,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R Z5195 u90 90),Z971,Z971⟩,⟨(R u71 Z2016 71),Z5791,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2949 121),(R Z6961 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4539 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1200,(R Z5322 u90 90),Z1200,Z1200⟩,⟨Z2213,Z6202,Z2213,Z2213⟩,⟨Z3352,(R Z7195 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4945 u90 90),Z519,Z519⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5408 u90 90) u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u126 Z2390 126),Z6732,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z7518,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z723 7),(R Z5060 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1768 36),(R Z5559 u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R Z2635 u52 52),(R Z6839 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3835,Z7769,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4279 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5224 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u40 Z2054 40),Z5844,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z3021 57),Z7002,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4616,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1233 u84 84),(R Z5342 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2240,(R Z6314 u80 80),Z2240,Z2240⟩,⟨Z3390,Z7266,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z582 76),(R Z4972 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1600 u93 93),Z5459,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2438,Z6752,Z2438,Z2438⟩,⟨Z3696,(R Z7578 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5080 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5584 u93 93),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨Z2665,Z6865,Z2665,Z2665⟩,Z3915⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4315 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1124 u94 94),(R Z5243 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z6014,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7062,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4698,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1358,(R Z5370 u90 90),Z1358,Z1358⟩,⟨Z2274,Z6422,Z2274,Z2274⟩,⟨Z3470,(R Z7355 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z632,Z5002,Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5511 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6783 u28 28) u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3754,Z7615,Z3754,Z3754⟩⟩,⟨⟨Z866,(R Z5116 u84 84),Z866,Z866⟩,⟨Z1902,Z5623,Z1902,Z1902⟩,⟨(R u126 Z2812 126),Z6895,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4159 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,(R Z5165 u84 84),Z935,Z935⟩,⟨Z1975,Z5745,Z1975,Z1975⟩,⟨(R u40 Z2888 40),(R Z6932 u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨Z290,(R Z4403 u93 93),Z290,Z290⟩,⟨(R u71 Z1169 71),Z5300,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2186,Z6134,Z2186,Z2186⟩,⟨Z3318,(R Z7129 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R Z462 u12 12),Z4927,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1393,(R (R Z5393 u90 90) u117 117),Z1393,Z1393⟩,⟨Z2336,Z6638,Z2336,Z2336⟩,⟨Z3534,(R Z7465 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5032 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1746,(R Z5544 u93 93),Z1746,Z1746⟩,⟨(R u116 Z2590 116),Z6812,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3808,Z7729,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4242,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5200 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2955 121),Z6975,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4554,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1206,(R (R Z5327 u90 90) u93 93),Z1206,Z1206⟩,⟨Z2221,Z6238,Z2221,Z2221⟩,⟨Z3359,Z7208,Z3359,Z3359⟩⟩,⟨⟨(R u76 Z525 76),(R Z4949 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5413 u90 90) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2396,(R Z6738 u28 28),Z2396,Z2396⟩,⟨Z3656,(R Z7527 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),(R Z5065 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1803,(R Z5564 u93 93),Z1803,Z1803⟩,⟨(R u116 Z2642 116),(R Z6844 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3858,Z7797,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R Z4288 u90 90),Z88,Z88⟩,⟨Z1079,(R Z5228 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2091 57),Z5954,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z7018,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4638,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z5346 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2244 36),(R Z6338 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3417,Z7275,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z592 76),(R Z4976 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5466,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u127 Z2444 127),Z6757,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3712,(R Z7589 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5086 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1833 36),Z5601,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2703 116),Z6880,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3947⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5259,Z1129,Z1129⟩,⟨Z2138,Z6034,Z2138,Z2138⟩,⟨(R u116 Z3105 116),(R Z7070 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4722,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R Z5375 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2281 76),Z6462,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3475,(R (R Z7401 u28 28) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z650 u93 93),Z5006,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1701 65),(R Z5515 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R Z6787 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3762,Z7634,Z3762,Z3762⟩⟩,⟨⟨Z882,(R Z5120 u84 84),Z882,Z882⟩,⟨(R Z1922 u117 117),Z5632,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2818 126),Z6901,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4126 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5142 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1937 40),Z5715,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2848,Z6910,Z2848,Z2848⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4383 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5265,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6070,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3207 126),(R Z7076 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4908 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,(R Z5380 u90 90),Z1375,Z1375⟩,⟨Z2310,Z6518,Z2310,Z2310⟩,⟨Z3501,(R Z7427 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u30 Z655 30),Z5012,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u36 Z1713 36),(R Z5532 u93 93),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u121 Z2541 121),(R Z6796 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3780,Z7672,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4178 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R (R Z5174 u84 84) u117 117),Z958,Z958⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5765,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6938 u80 80),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z295,(R Z4415 u93 93),Z295,Z295⟩,⟨Z1182,(R Z5314 u90 90),Z1182,Z1182⟩,⟨Z2202,Z6166,Z2202,Z2202⟩,⟨Z3326,Z7152,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z479 76),(R Z4937 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5399 u90 90) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6716 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z710 7),Z5040,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),(R Z5551 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2602 116),Z6822,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3824,(R Z7748 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4260 u90 90) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R Z5205 u90 90),Z1044,Z1044⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z5819 u117 117),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u121 Z2963 121),Z6985,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4570,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5333 u90 90) u93 93),Z1222,Z1222⟩,⟨Z2230,Z6266,Z2230,Z2230⟩,⟨Z3378,Z7241,Z3378,Z3378⟩⟩,⟨⟨Z538,Z4961,Z538,Z538⟩,⟨Z1554,(R Z5424 u93 93),Z1554,Z1554⟩,⟨(R Z2425 u63 63),Z6744,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3670,Z7542,Z3670,Z3670⟩⟩,⟨⟨Z761,(R Z5071 u84 84),Z761,Z761⟩,⟨(R Z1815 u100 100),(R Z5570 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2647 116),Z6852,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3863,Z7822,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,(R Z5233 u93 93),Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z5974,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7054,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4662,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1277 121),(R Z5363 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2253 36),Z6374,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3428,(R Z7298 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4983,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1659,Z5479,Z1659,Z1659⟩,⟨(R u40 Z2463 40),Z6766,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3722,(R Z7596 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5102 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5610,Z1885,Z1885⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6888,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4131 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5149 u84 84),Z917,Z917⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,⟨(R u127 Z2856 127),Z6920,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z269,(R Z4391 u93 93),Z269,Z269⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R u127 Z3256 127),(R Z7097 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4917 u84 84) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,(R Z5385 u90 90),Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),Z6586,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3509,(R (R Z7445 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u30 Z664 30),Z5016,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u36 Z1723 36),(R Z5536 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2556 u117 117),Z6802,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R Z7690 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4192 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),(R (R Z5188 u84 84) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z5772,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6949 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4526,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1195,(R Z5319 u90 90),Z1195,Z1195⟩,⟨Z2209,Z6186,Z2209,Z2209⟩,⟨Z3337,(R Z7173 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z514 u12 12),(R Z4942 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1473 u61 61),(R (R Z5404 u90 90) u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3579,Z7508,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5057 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R (R Z5555 u93 93) u117 117),Z1763,Z1763⟩,⟨Z2629,Z6835,Z2629,Z2629⟩,⟨Z3829,(R Z7755 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4272 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1070 u93 93),Z5216,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z5828 u117 117),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4598,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5337 u90 90) u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2237,(R Z6302 u80 80),Z2237,Z2237⟩,⟨Z3385,(R Z7250 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z576 76),(R Z4969 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u127 Z1589 127),Z5455,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2433 127),(R Z6749 u80 80),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3691,Z7551,Z3691,Z3691⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5077 u84 84) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1820 36),(R Z5575 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2655,Z6860,Z2655,Z2655⟩,Z3875⟩⟩,⟨⟨⟨Z141,(R Z4303 u90 90),Z141,Z141⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z5994,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3059 121),Z7059,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4674,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5367 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2269,Z6402,Z2269,Z2269⟩,⟨Z3445,(R Z7303 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z620,(R Z4987 u117 117),Z620,Z620⟩,⟨(R u1 Z1675 1),Z5492,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6779 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3738,Z7608,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5618,Z1897,Z1897⟩,⟨(R (R Z2743 u54 54) u61 61),Z6892,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4147 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z5157 u84 84),Z926,Z926⟩,⟨(R Z1972 u104 104),Z5740,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2869 127),Z6925,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z287,(R Z4396 u93 93),Z287,Z287⟩,⟨(R u71 Z1163 71),Z5289,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2180,Z6118,Z2180,Z2180⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7117,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z459,(R Z4923 u93 93),Z459,Z459⟩,⟨Z1390,(R Z5390 u90 90),Z1390,Z1390⟩,⟨Z2328,Z6614,Z2328,Z2328⟩,⟨Z3522,(R Z7454 u80 80),Z3522,Z3522⟩⟩,⟨⟨Z696,Z5027,Z696,Z696⟩,⟨Z1729,(R Z5540 u93 93),Z1729,Z1729⟩,⟨(R (R Z2584 u52 52) u58 58),Z6809,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3803,Z7712,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4214,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5197 u90 90),Z973,Z973⟩,⟨(R u71 Z2018 71),Z5793,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),Z6964,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4542,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1201,(R (R Z5323 u90 90) u117 117),Z1201,Z1201⟩,⟨Z2216,Z6206,Z2216,Z2216⟩,⟨Z3353,Z7203,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z520 76),(R Z4946 u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5409 u90 90),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u126 Z2391 126),(R Z6733 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3645,(R Z7523 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z725 7),(R Z5062 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1770 36),(R Z5560 u93 93),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2637 u52 52),(R Z6840 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3837,Z7772,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4283 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z7003,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4622,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1234 u84 84),(R Z5343 u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2241,(R Z6318 u80 80),Z2241,Z2241⟩,⟨Z3412,Z7268,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z586 76),(R Z4973 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,Z5461,Z1606,Z1606⟩,⟨(R u127 Z2439 127),Z6753,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3707,Z7581,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5081 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),Z5598,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 Z2693 116),Z6866,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4316 u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1126 u94 94),Z5244,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z6018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7064,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4702,Z387,Z387⟩,⟨Z1361,(R Z5371 u90 90),Z1361,Z1361⟩,⟨(R u76 Z2275 76),Z6434,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3471,Z7370,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u93 93),Z5003,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1695 65),(R Z5512 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6784 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3756,Z7617,Z3756,Z3756⟩⟩,⟨⟨Z875,(R Z5117 u84 84),Z875,Z875⟩,⟨Z1919,Z5625,Z1919,Z1919⟩,⟨(R u126 Z2813 126),Z6897,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z5166 u84 84),Z938,Z938⟩,⟨(R Z1976 u104 104),Z5750,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6933 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z291,(R (R Z4407 u93 93) u117 117),Z291,Z291⟩,⟨(R u71 Z1171 71),Z5301,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3319,(R Z7130 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z464 u12 12),Z4928,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u76 Z1426 76),(R Z5394 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2342 u125 125),Z6650,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3545,(R Z7468 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z703 u94 94),Z5034,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1755,(R Z5546 u93 93),Z1755,Z1755⟩,⟨Z2593,Z6814,Z2593,Z2593⟩,⟨Z3809,(R Z7737 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4254 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5201 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5804,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z6976,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4555,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1207,(R (R Z5329 u90 90) u93 93),Z1207,Z1207⟩,⟨Z2222,Z6242,Z2222,Z2222⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z526 76),(R Z4950 u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5415 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3658,(R Z7528 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z748 71),(R Z5066 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1805,(R Z5566 u93 93),Z1805,Z1805⟩,⟨(R u116 Z2643 116),(R Z6845 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3859,Z7799,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5229 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z5958,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7019,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4650,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5347 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R Z6346 u80 80),Z2245,Z2245⟩,⟨Z3422,(R Z7293 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4977 u93 93),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5471,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u127 Z2446 127),Z6760,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3713,(R Z7590 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u65 Z840 65),(R Z5089 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z5602,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6884,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4358,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,(R Z6042 u80 80),Z2151,Z2151⟩,⟨(R u116 Z3117 116),(R (R Z7072 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4904 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,(R Z5376 u90 90),Z1368,Z1368⟩,⟨(R u76 Z2284 76),Z6466,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3488,(R Z7404 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z651 u93 93),Z5007,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1703 65),(R Z5516 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),(R Z6789 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3763,Z7636,Z3763,Z3763⟩⟩,⟨⟨Z887,(R Z5121 u84 84),Z887,Z887⟩,⟨(R Z1923 u117 117),Z5633,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,(R Z4108 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29983 ok29983)
