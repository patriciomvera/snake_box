import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s21876 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265042150715703230492) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 128656551526476) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14430134467) (lf 1693419988264583256)) (node (node (lf 112711552868493) (lf 954875276826345512) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607917) (lf 136354475212896) (lf 132504104607917) (lf 132504104607917)) (lf 52232909840411) (lf 3227943)) (node (node (lf 1745045) (lf 1053936877918961708) (lf 1745045) (lf 1745045)) (node (lf 869299194036617376) (lf 999873890375745544) (lf 869299194036617376) (lf 869299194036617376)) (lf 15504007331) (lf 3482023)) (node (node (lf 990879889489084556) (lf 9150666030031676768320) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 119310502109321) (lf 855785095679164458) (lf 119310502109321) (lf 119310502109321)) (lf 7315497005) (lf 963882479503720524))) (node (node (node (lf 1335443) (lf 8265105201110486532124) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 8634085149367948017748) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 17249018097)) (node (node (lf 1433735) (lf 1080981565829988392) (lf 1433735) (lf 1433735)) (node (lf 135802102669463) (lf 131957099724906) (lf 135802102669463) (lf 135802102669463)) (lf 15101305045) (lf 3211591)) (node (node (lf 118209782145171) (lf 9150666019036560490540) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042054213) (lf 972858889278636052) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941351) (lf 3506557)) (node (node (lf 12819095707) (lf 9150548940839411433544) (lf 12819095707) (lf 12819095707)) (node (lf 1053955576194228418) (lf 122058139484230) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 132507192090831) (lf 1117010364392734806))) (node (node (node (lf 13221601413) (lf 954857684640038952) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8634085150467459645526) (lf 3288719399) (lf 3288719399)) (lf 1108007568621101206) (lf 3293449)) (node (node (lf 401425) (lf 1117019159478976552) (lf 401425) (lf 401425)) (node (lf 16711688377) (lf 6124985639985762959368) (lf 16711688377) (lf 16711688377)) (lf 1008928926440472734) (lf 3424597)) (node (node (lf 828750302433935496) (lf 8486529194683838267446) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 117111478853765) (lf 909809593067552790) (lf 117111478853765) (lf 117111478853765)) (lf 6912811049) (lf 123154362794024)) (node (node (lf 123708011454623) (lf 128656283091016) (lf 123708011454623) (lf 123708011454623)) (lf 990904631520952460) (lf 1153054011731837104) (lf 1117019160485757030))) (node (node (node (lf 13490004101) (lf 954868679756480552) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 15435874394) (lf 16040583343) (lf 16040583343)) (lf 136903762043093) (lf 3211543)) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 7969741112153366380552) (lf 12819292335) (lf 12819292335)) (lf 123709890961569) (lf 3342687)) (node (node (lf 18143888236557) (lf 8265105220901695832128) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 828755801064947750) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131407411765419) (lf 963870384875814966)) (node (node (lf 1417379) (lf 1053954470105006156) (lf 1417379) (lf 1417379)) (lf 7584096335) (lf 991349) (lf 1008892084880736284)))) (node (node (node (node (lf 155659) (lf 109961632350236) (lf 155659) (lf 155659)) (node (lf 2751782921) (lf 8265105231896812109908) (lf 2751782921) (lf 2751782921)) (lf 48933972254741) (lf 1153058410315055288)) (node (node (lf 112711552966797) (lf 1080976068271767592) (lf 112711552966797) (lf 112711552966797)) (node (lf 1080969475564880044) (lf 8855491123045232099428) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 104576584816600607743361050) (lf 3457325)) (node (node (lf 1237015) (lf 8634085127377715462188) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 7231799293808627335180) (lf 1597507) (lf 1597507)) (lf 1876069) (lf 3408249)) (node (node (lf 2214846487) (lf 8633995070778330677320) (lf 2214846487) (lf 2214846487)) (node (lf 118760746287240) (lf 972874282441424944) (lf 118760746287240) (lf 118760746287240)) (lf 15906726061) (lf 963886877550231636))) (node (node (node (lf 872488965) (lf 10469720092) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 8486529211176512684116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 47834326425623) (lf 17248952513)) (node (node (lf 1695919) (lf 1035951066443415592) (lf 1695919) (lf 1695919)) (node (lf 855785096552431766) (lf 720652914447876108) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832803997) (lf 3162443)) (node (node (lf 12416376981) (lf 7896107283534492270646) (lf 12416376981) (lf 12416376981)) (node (lf 97926681079912863791333380) (lf 828750302432985110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135255434215590) (lf 774704900767711243)) (node (node (lf 14966841503) (lf 8634085142770878251080) (lf 14966841503) (lf 14966841503)) (node (lf 1679437) (lf 1071978769453793374) (lf 1679437) (lf 1679437)) (lf 131407411994831) (lf 1106010))) (node (node (node (lf 1105927) (lf 1053936877918584872) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 8855464093750886432854) (lf 7449468971) (lf 7449468971)) (lf 66526426882133) (lf 3244301)) (node (node (lf 10805715081) (lf 1117024657037197352) (lf 10805715081) (lf 10805715081)) (node (lf 1556650) (lf 7969660047360073564168) (lf 1556650) (lf 1556650)) (lf 122609909481630) (lf 3178841)) (node (node (lf 972878685320413320) (lf 126456051843126) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125907840311429) (lf 882806692369694746) (lf 125907840311429) (lf 125907840311429)) (lf 8121000009) (lf 136348502523944)) (node (node (lf 12953329809) (lf 954875277229064268) (lf 12953329809) (lf 12953329809)) (lf 1062970472097415308) (lf 140753663525040) (lf 1117024658043895920))) (node (node (node (lf 221195) (lf 1053947873035026472) (lf 221195) (lf 221195)) (node (lf 62125695688745) (lf 16107044954) (lf 62125695688745) (lf 62125695688745)) (lf 15101272279) (lf 3162395)) (node (node (lf 1243008891726479364) (lf 8412634126500250615852) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 35738356162593) (lf 792708305905909768) (lf 35738356162593) (lf 35738356162593)) (lf 1153045214564941984) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 1026926274868363328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 40136939708425) (lf 8191147093527231856678) (lf 40136939708425) (lf 40136939708425)) (lf 1071986469458493610) (lf 1116998269764829248)) (node (node (lf 1876141) (lf 8412724216084984234060) (lf 1876141) (lf 1876141)) (lf 7584096329) (lf 8121147495) (lf 1080949679992406044)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855355975473992138780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 9150548947436481200212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 117112149942421) (lf 1007707)) (node (node (lf 918828892453732493) (lf 1008922871206674472) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (lf 6241869901) (lf 3408193)) (node (node (lf 10256777044239291965446) (lf 9150611975841031946284) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14161584323) (lf 828753600296828940) (lf 14161584323) (lf 14161584323)) (lf 15906676933) (lf 3539321)) (node (node (lf 6375596059) (lf 7896161336625625464904) (lf 6375596059) (lf 6375596059)) (node (lf 58829979639883) (lf 972881985465417790) (lf 58829979639883) (lf 58829979639883)) (lf 15906676941) (lf 1080980467862077524))) (node (node (node (lf 4630618117) (lf 123155772080156) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 8855473099850629562452) (lf 97318390292621) (lf 97318390292621)) (lf 135804653084887) (lf 3195139)) (node (node (lf 2214731789) (lf 15033172008) (lf 2214731789) (lf 2214731789)) (node (lf 1107989974220062870) (lf 101166210785318) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 53332690034775) (lf 3178833)) (node (node (lf 10805747849) (lf 109963377180726) (lf 10805747849) (lf 10805747849)) (node (lf 125907571876035) (lf 828759098526138390) (lf 125907571876035) (lf 125907571876035)) (lf 8121016421) (lf 1116978478555529244)) (node (node (lf 53330676293649) (lf 8855464086054305038408) (lf 53330676293649) (lf 53330676293649)) (node (lf 5167947789) (lf 1071967769371164742) (lf 5167947789) (lf 5167947789)) (lf 1080995317913600174) (lf 1117015861950873696))) (node (node (node (lf 581639) (lf 918834384642424872) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 9150639020528540401750) (lf 11879702695) (lf 11879702695)) (lf 53332287332425) (lf 3211535)) (node (node (lf 1543675923) (lf 7379562415175108132908) (lf 1543675923) (lf 1543675923)) (node (lf 4362575901) (lf 6493947543058389352456) (lf 4362575901) (lf 4362575901)) (lf 6510338081) (lf 3359067)) (node (node (lf 10404368998033136959498) (lf 136351656640566) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412634141899923931268) (lf 747685503771656224) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121098281) (lf 1008900880973791243)) (node (node (lf 8265006124671624773776) (lf 9150539935839179931724) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 909391) (lf 1007715) (lf 16644104312))) (node (node (node (lf 42334217707533) (lf 918844280247222312) (lf 42334217707533) (lf 42334217707533)) (node (lf 62126769446957) (lf 125359358771296) (lf 62126769446957) (lf 62126769446957)) (lf 123709622493385) (lf 3391773)) (node (node (lf 14295408787) (lf 112161729380396) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047604256) (lf 882806691161735176) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 7181475939) (lf 3506533)) (node (node (lf 88521223397517) (lf 123158187999296) (lf 88521223397517) (lf 88521223397517)) (node (lf 48933166964745) (lf 101166210400294) (lf 48933166964745) (lf 48933166964745)) (lf 7315742821) (lf 963880280480464968)) (node (node (lf 30239321546787) (lf 123158993305676) (lf 30239321546787) (lf 30239321546787)) (lf 1728595) (lf 16712130791) (lf 8855211860285916020764)))) (node (node (node (node (lf 1597573) (lf 8412670146501176623132) (lf 1597573) (lf 1597573)) (node (lf 15772000427) (lf 1117009263874228308) (lf 15772000427) (lf 15772000427)) (lf 990910679573217428) (lf 2105581)) (node (node (lf 1302673) (lf 14227767336) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 9150666050922397696102) (lf 1499191) (lf 1499191)) (lf 6510321693) (lf 3547567)) (node (node (lf 12282224791) (lf 126455380754476) (lf 12282224791) (lf 12282224791)) (node (lf 1017928978064244931) (lf 8191264172823892541452) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 7449927719) (lf 3391869)) (node (node (lf 10805829783) (lf 9150539933640156676168) (lf 10805829783) (lf 10805829783)) (node (lf 113813212455107) (lf 909834889216999492) (lf 113813212455107) (lf 113813212455107)) (lf 62129856929895) (lf 1008923973335646294))) (node (node (node (lf 1122437) (lf 126454307012636) (lf 1122437) (lf 1122437)) (node (lf 15906218125) (lf 131955623329876) (lf 15906218125) (lf 15906218125)) (lf 1108007568621101266) (lf 3178761)) (node (node (lf 3288473609) (lf 1117018059967332392) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 6124949611188743929864) (lf 12953526455) (lf 12953526455)) (lf 12913153249393488019486) (lf 3293521)) (node (node (lf 14564139157) (lf 117659958689846) (lf 14564139157) (lf 14564139157)) (node (lf 117111747322053) (lf 999900282413105174) (lf 117111747322053) (lf 117111747322053)) (lf 7584145481) (lf 109960223064104)) (node (node (lf 10805829789) (lf 9150620998433449492552) (lf 10805829789) (lf 10805829789)) (lf 112713566560397) (lf 925807) (lf 1080989263955099748))) (node (node (node (lf 1122313) (lf 1035927976698888232) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1117015860944044122) (lf 12819226795) (lf 12819226795)) (lf 12691792317210438565960) (lf 3195157)) (node (node (lf 10134659219) (lf 8486403088396713525292) (lf 10134659219) (lf 10134659219)) (node (lf 35738356211743) (lf 720650711867850760) (lf 35738356211743) (lf 35738356211743)) (lf 123710025212065) (lf 3490139)) (node (node (lf 10671579283) (lf 7896161332227578953792) (lf 10671579283) (lf 10671579283)) (node (lf 56630687899719) (lf 855785095008075808) (lf 56630687899719) (lf 56630687899719)) (lf 61030076604459) (lf 11543085063)) (node (node (lf 1859747) (lf 9150548943038434689100) (lf 1859747) (lf 1859747)) (lf 14966972619) (lf 2023651) (lf 900805692213231644))) (node (node (node (lf 81000834017446539126980612) (lf 1053952271081603112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 126458870415456) (lf 106114751783085) (lf 106114751783085)) (lf 15101272265) (lf 3211553)) (node (node (lf 1286293) (lf 8412679162496524402732) (lf 1286293) (lf 1286293)) (node (lf 141300197744825) (lf 999900281473581064) (lf 141300197744825) (lf 141300197744825)) (lf 15369789635) (lf 3457387)) (node (node (lf 121506572230797) (lf 126456722931776) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933166948361) (lf 1071957877524906022) (lf 48933166948361) (lf 48933166948361)) (lf 7584194637) (lf 1117002667811340360)) (node (node (lf 127005875298467) (lf 125358016593996) (lf 127005875298467) (lf 127005875298467)) (lf 5839151123) (lf 16577781943) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 90117) (lf 8633977032190565351452) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 9150666036628746534988) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14430134419) (lf 136905775325369)) (node (node (lf 95118293049477) (lf 963882476215304232) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030833297) (lf 8855473108646722584676) (lf 132503030833297) (lf 132503030833297)) (lf 104576584825608357357961290) (lf 3195179)) (node (node (lf 10537312389) (lf 1080958476085837868) (lf 10537312389) (lf 10537312389)) (node (lf 1153027620231119024) (lf 8191264170624869285896) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15772442819) (lf 3391859)) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14497161412) (lf 855785096081817648) (lf 14497161412) (lf 14497161412)) (lf 16175177963) (lf 112159246467148))) (node (node (node (lf 1597587) (lf 8855401011470265925660) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8855446078252865290324) (lf 26941055131661) (lf 26941055131661)) (lf 52232775721031) (lf 17249018081)) (node (node (lf 1695879) (lf 14362001448) (lf 1695879) (lf 1695879)) (node (lf 135802505322663) (lf 136355146301546) (lf 135802505322663) (lf 135802505322663)) (lf 15101305037) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 131952938975276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55531042086981) (lf 828747003898052630) (lf 55531042086981) (lf 55531042086981)) (lf 135255904018658) (lf 3539325)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (node (lf 128656686547147) (lf 130854232637510) (lf 128656686547147) (lf 128656686547147)) (lf 132507192090799) (lf 14362402902))) (node (node (node (lf 1220741) (lf 963864884028997672) (lf 1220741) (lf 1220741)) (node (lf 4228259887) (lf 8855446079352376918102) (lf 4228259887) (lf 4228259887)) (lf 1777753) (lf 3326217)) (node (node (lf 9731940489) (lf 15435874344) (lf 9731940489) (lf 9731940489)) (node (lf 2039993) (lf 6493920521460625080328) (lf 2039993) (lf 2039993)) (lf 123160269340830) (lf 3473749)) (node (node (lf 972865490509791368) (lf 8855464076158700388406) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 125907571875973) (lf 972859988790263830) (lf 125907571875973) (lf 125907571875973)) (lf 8121098341) (lf 125353386082344)) (node (node (lf 10805813393) (lf 9150666034429723279432) (lf 10805813393) (lf 10805813393)) (lf 1062962225558880396) (lf 132507124990128) (lf 15436144742))) (node (node (node (lf 13490069641) (lf 963875879145439272) (lf 13490069641) (lf 13490069641)) (node (lf 1450033) (lf 1080992560946430042) (lf 1450033) (lf 1450033)) (lf 14564384981) (lf 3227927)) (node (node (lf 14161240211) (lf 7822338316140471222316) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 8191102041038283653128) (lf 12819292319) (lf 12819292319)) (lf 1153045214564942040) (lf 3408225)) (node (node (lf 18143888187405) (lf 8412679173491640680512) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 828759099599880230) (lf 1646665) (lf 1646665)) (lf 129207851638955) (lf 1008906381149601846)) (node (node (lf 15369347235) (lf 1080976068271882316) (lf 15369347235) (lf 15369347235)) (lf 6510190665) (lf 958565) (lf 1026906483658653724)))) (node (node (node (node (lf 548875) (lf 7822338307344378200092) (lf 548875) (lf 548875)) (node (lf 3288670217) (lf 8412679184486756958292) (lf 3288670217) (lf 3288670217)) (lf 102762974726248130400632900) (lf 136905708208312)) (node (node (lf 774704907479523460) (lf 1117004865827602472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1080961229026328720) (lf 9150639028225121796196) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1810525) (lf 3522861)) (node (node (lf 47832446984211) (lf 123156845821996) (lf 47832446984211) (lf 47832446984211)) (node (lf 4765294659) (lf 675616914617319436) (lf 4765294659) (lf 4765294659)) (lf 7315693637) (lf 3424633)) (node (node (lf 4228128799) (lf 8855355999663247949896) (lf 4228128799) (lf 4228128799)) (node (lf 14497161352) (lf 1071953475719970864) (lf 14497161352) (lf 14497161352)) (lf 16175177957) (lf 1008922873824018516))) (node (node (node (lf 1409359877) (lf 8412724189696705167388) (lf 1409359877) (lf 1409359877)) (node (lf 11068532865973856059404) (lf 8855464092651374805076) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 52232641372183) (lf 17248821441)) (node (node (lf 927837191354318982) (lf 1053965465221333032) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1107989974287311014) (lf 792710508083281932) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 14832738461) (lf 3195211)) (node (node (lf 14563860629) (lf 8265042165009354391606) (lf 14563860629) (lf 14563860629)) (node (lf 97926681115941660810297348) (lf 720658408449245206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 135255904018598) (lf 954848891969896476)) (node (node (lf 1318945) (lf 9150593976835685220424) (lf 1318945) (lf 1318945)) (node (lf 5167996997) (lf 972885277557702724) (lf 5167996997) (lf 5167996997)) (lf 131407411994799) (lf 737291))) (node (node (node (lf 73735) (lf 1080958476085461032) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 125358687682646) (lf 4228243495) (lf 4228243495)) (lf 53332287348809) (lf 3260685)) (node (node (lf 11879456905) (lf 16107044904) (lf 11879456905) (lf 11879456905)) (node (lf 1556634) (lf 6493929528659879837704) (lf 1556634) (lf 1556634)) (lf 1843297) (lf 3227993)) (node (node (lf 1269787) (lf 128655075131446) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 999900282681540634) (lf 125908377182341) (lf 125908377182341)) (lf 8120999977) (lf 1105960)) (node (node (lf 15100813457) (lf 8265096220299510841420) (lf 15100813457) (lf 15100813457)) (lf 647243) (lf 958563) (lf 16107233392))) (node (node (node (lf 352267) (lf 1080969471201902632) (lf 352267) (lf 352267)) (node (lf 62126769446959) (lf 16643981402) (lf 62126769446959) (lf 62126769446959)) (lf 136903762043081) (lf 3195163)) (node (node (lf 1243039678521843716) (lf 8633995055385167888428) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1441187619047702576) (lf 7453277314084833198088) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1153045214564909216) (lf 3375461)) (node (node (lf 85837127663781805736280076) (lf 1116998268757950528) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5973286983) (lf 8781442903887011250214) (lf 5973286983) (lf 5973286983)) (lf 1062978719843958954) (lf 12886007872)) (node (node (lf 15369347205) (lf 8634085144969901506636) (lf 15369347205) (lf 15369347205)) (lf 12396644405983100600336) (lf 8121147479) (lf 1116978477548240924)))) (node (node (node (node (lf 1106053) (lf 9150503880653881835548) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 117661971955796) (lf 11745468587) (lf 11745468587)) (lf 119311307415701) (lf 1007677)) (node (node (lf 918828892453707908) (lf 1026937269984591912) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691405331) (lf 136354743648356) (lf 3691405331) (lf 3691405331)) (lf 6241869853) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 125355869110316) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 8781397853597086302220) (lf 15235326147) (lf 15235326147)) (lf 129757741859012) (lf 3187075)) (node (node (lf 6375596055) (lf 8265096218100487585864) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 999903583229689918) (lf 58829979607107) (lf 58829979607107)) (lf 15906676909) (lf 1117009264881107028))) (node (node (node (lf 4630683653) (lf 8855464061865049227292) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 126458065109076) (lf 11611234445) (lf 11611234445)) (lf 122610110881943) (lf 3318163)) (node (node (lf 3288473613) (lf 1035953265466703912) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 101166210834470) (lf 12953526455) (lf 12953526455)) (lf 53332690034719) (lf 3211601)) (node (node (lf 12416458901) (lf 112162400469046) (lf 12416458901) (lf 12416458901)) (node (lf 117111747289283) (lf 7969786155846221561878) (lf 117111747289283) (lf 117111747289283)) (lf 6913040457) (lf 10470088732)) (node (node (lf 10625612834976808796176) (lf 9150611991234194735176) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 7315496973) (lf 999917870841004102) (lf 7315496973) (lf 7315496973)) (lf 1080995317645164718) (lf 15033491552))) (node (node (node (lf 1122439) (lf 954863182198259752) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 66526963769429) (lf 3244303)) (node (node (lf 1812111379) (lf 8855301941074556616748) (lf 1812111379) (lf 1812111379)) (node (lf 4094009373) (lf 828747002958528520) (lf 4094009373) (lf 4094009373)) (lf 6510288929) (lf 3391835)) (node (node (lf 87421711769747) (lf 9150485886046581620800) (lf 87421711769747) (lf 87421711769747)) (node (lf 8412670170696942895236) (lf 8191102054232423186464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7583899689) (lf 1080958477629521964)) (node (node (lf 2886000675) (lf 116561923440716) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 1007699) (lf 16643981323))) (node (node (node (lf 42334217805837) (lf 954873077803057192) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416572945) (lf 8634112177562782056544) (lf 35737416572945) (lf 35737416572945)) (lf 15101272277) (lf 3490077)) (node (node (lf 10537312403) (lf 8634031084182186917932) (lf 10537312403) (lf 10537312403)) (node (lf 1441187618913386528) (lf 101164197134344) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 7181492323) (lf 3539301)) (node (node (lf 121506840682651) (lf 8855464081656258527296) (lf 121506840682651) (lf 121506840682651)) (node (lf 5973286981) (lf 909828290939273254) (lf 5973286981) (lf 5973286981)) (lf 7315742797) (lf 109960223211592)) (node (node (lf 30239724216359) (lf 8634103159368411021388) (lf 30239724216359) (lf 30239724216359)) (lf 5839167571) (lf 16712130775) (lf 9150359765465805717532)))) (node (node (node (node (lf 1204359) (lf 8486457122796149047324) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 14227816532) (lf 15772016811) (lf 15772016811)) (lf 972894631594852500) (lf 2105565)) (node (node (lf 1433745) (lf 1008923970718318632) (lf 1433745) (lf 1433745)) (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (lf 6241820749) (lf 3195205)) (node (node (lf 14429708439) (lf 8855491092258906521644) (lf 14429708439) (lf 14429708439)) (node (lf 1613893) (lf 6494001592850987663380) (lf 1613893) (lf 1613893)) (lf 6912794663) (lf 3416479)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (node (lf 129206509478091) (lf 972885284000301124) (lf 129206509478091) (lf 129206509478091)) (lf 62129856897071) (lf 1026938371845161046))) (node (node (node (lf 13221568645) (lf 136349911810076) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 136353669906516) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 999917878962176150) (lf 3211529)) (node (node (lf 139273) (lf 15301640232) (lf 139273) (lf 139273)) (node (lf 136902151184567) (lf 6493884492663606050824) (lf 136902151184567) (lf 136902151184567)) (lf 123710025162959) (lf 3342673)) (node (node (lf 12416458889) (lf 12214550582) (lf 12416458889) (lf 12416458889)) (node (lf 125907840344261) (lf 1071957876451164182) (lf 125907840344261) (lf 125907840344261)) (lf 7584145449) (lf 112159246352424)) (node (node (lf 123705863954589) (lf 126457259802696) (lf 123705863954589) (lf 123705863954589)) (lf 121509793800333) (lf 7584210993) (lf 1080989262411497483))) (node (node (node (lf 9740205138888510980100) (lf 1080963973643681832) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16040452267) (lf 15033172058) (lf 16040452267) (lf 16040452267)) (lf 12691900407449987498056) (lf 3277077)) (node (node (lf 10403094675) (lf 8633977040986658373676) (lf 10403094675) (lf 10403094675)) (node (lf 12953575607) (lf 6494001586253917896712) (lf 12953575607) (lf 12953575607)) (lf 141302345490649) (lf 3539291)) (node (node (lf 86871888846994) (lf 8265096213702441074752) (lf 86871888846994) (lf 86871888846994)) (node (lf 98530627489893313900199942) (lf 101165807747104) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 109412288176133265261609034) (lf 11543830572)) (node (node (lf 11476983971) (lf 117661435084876) (lf 11476983971) (lf 11476983971)) (lf 16040714443) (lf 2023635) (lf 918820090991149084))) (node (node (node (lf 81000834017453136398098442) (lf 1080973869248479272) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 132503030849709) (lf 128657893703776) (lf 132503030849709) (lf 132503030849709)) (lf 16711950553) (lf 3244321)) (node (node (lf 14295474325) (lf 8855401020266358947884) (lf 14295474325) (lf 14295474325)) (node (lf 106115691323553) (lf 855758700689211400) (lf 106115691323553) (lf 106115691323553)) (lf 15369789603) (lf 3506539)) (node (node (lf 88521223348365) (lf 8855491103254022799424) (lf 88521223348365) (lf 88521223348365)) (node (lf 729161) (lf 909818389160575014) (lf 729161) (lf 729161)) (lf 7584194605) (lf 13422878792)) (node (node (lf 127005875364007) (lf 8855473095452583051340) (lf 127005875364007) (lf 127005875364007)) (lf 14430150867) (lf 16577650871) (lf 9150449837458353291292))))) (node (node (node (node (node (lf 155653) (lf 8855337961075482624028) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 131955086458956) (lf 26940786663433) (lf 26940786663433)) (lf 963886882651390098) (lf 140754200477912)) (node (node (lf 112710479093893) (lf 1008918473160097832) (lf 112710479093893) (lf 112710479093893)) (node (lf 132504104607889) (lf 9150621013826612281444) (lf 132504104607889) (lf 132504104607889)) (lf 104576584825608357357961242) (lf 3391789)) (node (node (lf 117108525670533) (lf 1116987273641672748) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231119008) (lf 5903633720499123699724) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 15772442787) (lf 3252619)) (node (node (lf 990879889489035404) (lf 136352327729216) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760746287240) (lf 972878686393663536) (lf 118760746287240) (lf 118760746287240)) (lf 15906726117) (lf 1117004866834595916))) (node (node (node (lf 1597603) (lf 9150548916650155622428) (lf 1597603) (lf 1597603)) (node (lf 11068316686594672508940) (lf 9150593983432754987092) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 52232775720983) (lf 17249018049)) (node (node (lf 1433759) (lf 737320) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 136355548954736) (lf 135802505322647) (lf 135802505322647)) (lf 15101304989) (lf 3260743)) (node (node (lf 10805764245) (lf 136350985551916) (lf 10805764245) (lf 10805764245)) (node (lf 55531042021381) (lf 6125039690877872898070) (lf 55531042021381) (lf 55531042021381)) (lf 1108016365720846502) (lf 3383707)) (node (node (lf 12819095703) (lf 1117002666804461640) (lf 12819095703) (lf 12819095703)) (node (lf 128656552321218) (lf 999917876880851032) (lf 128656552321218) (lf 128656552321218)) (lf 132507192058063) (lf 14362001419))) (node (node (node (lf 13221666949) (lf 1026915279751708712) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 9150593984532266614870) (lf 7449485359) (lf 7449485359)) (lf 53332287348821) (lf 3178765)) (node (node (lf 10805715085) (lf 1080992560946429992) (lf 10805715085) (lf 10805715085)) (node (lf 16711688377) (lf 828743704423596040) (lf 16711688377) (lf 16711688377)) (lf 123160269275294) (lf 3490133)) (node (node (lf 972878684649324680) (lf 125356540198966) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 125908377247941) (lf 828753601236353050) (lf 125908377247941) (lf 125908377247941)) (lf 7584129097) (lf 126452897726504)) (node (node (lf 15100813469) (lf 131954818023496) (lf 15100813469) (lf 15100813469)) (lf 1062970472097464460) (lf 1153054011731837104) (lf 15435874315))) (node (node (node (lf 900799099506311300) (lf 1026926274868150312) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941189365801) (lf 1117021358502264922) (lf 26941189365801) (lf 26941189365801)) (lf 123709622509769) (lf 3277079)) (node (node (lf 945840594210685075) (lf 918828888023990316) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 864796144030826654) (lf 765686708141637640) (lf 864796144030826654) (lf 864796144030826654)) (lf 1013431976714764448) (lf 3440993)) (node (node (lf 33537319477261) (lf 8855401031261475225664) (lf 33537319477261) (lf 33537319477261)) (node (lf 4899528773) (lf 792724798580326438) (lf 4899528773) (lf 4899528773)) (lf 1071986469458690250) (lf 12214919222)) (node (node (lf 1876131) (lf 1117004865827717196) (lf 1876131) (lf 1876131)) (lf 7583932489) (lf 958549) (lf 1035913683047612444)))) (node (node (node (node (lf 548883) (lf 8265060165114212745244) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 8634040113371674230868) (lf 1400875) (lf 1400875)) (lf 102762974726248130400632852) (lf 140754200232120)) (node (node (lf 918820095555379332) (lf 13690830888) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1080969475564880016) (lf 128658162139236) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 6510321755) (lf 3309873)) (node (node (lf 47832447049751) (lf 8634103141776224976940) (lf 47832447049751) (lf 47832447049751)) (node (lf 5033746499) (lf 7453160222693544607756) (lf 5033746499) (lf 5033746499)) (lf 13134604257418382426180) (lf 3449251)) (node (node (lf 6375612447) (lf 9150503904843137646664) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 8781623053369664536624) (lf 1663051) (lf 1663051)) (lf 16175177933) (lf 1026937272333533268))) (node (node (node (lf 4630585349) (lf 8486511165991677591580) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865974057410572) (lf 9150611997831264501844) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 103367511432038939215151126) (lf 1157561459784024256)) (node (node (lf 1187857) (lf 1080987063388209192) (lf 1187857) (lf 1187857)) (node (lf 1107989974287310998) (lf 101164466003980) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 1008927826794610844) (lf 3244363)) (node (node (lf 14563942551) (lf 8855337975369133785142) (lf 14563942551) (lf 14563942551)) (node (lf 112713432342723) (lf 6494001593950499291158) (lf 112713432342723) (lf 112713432342723)) (lf 1108016365720846502) (lf 963856091224653852)) (node (node (lf 53330676293663) (lf 123158724870216) (lf 53330676293663) (lf 53330676293663)) (node (lf 5167996941) (lf 8191327254005001420868) (lf 5167996941) (lf 5167996941)) (lf 1080995317913796814) (lf 1026943867054456843))) (node (node (node (lf 188423) (lf 1116987273641295912) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 8855473100950141190230) (lf 7449600047) (lf 7449600047)) (lf 66526963769431) (lf 3326221)) (node (node (lf 11879587985) (lf 16643981352) (lf 11879587985) (lf 11879587985)) (node (lf 1392794) (lf 828744803935240200) (lf 1392794) (lf 1392794)) (lf 6510338137) (lf 3277145)) (node (node (lf 10404098780955983101962) (lf 9150666024534118629430) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670172896167502018) (lf 6494001599448057430048) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 6778593321) (lf 327691)) (node (node (lf 15101075617) (lf 8634031101774372962380) (lf 15101075617) (lf 15101075617)) (lf 647239) (lf 958547) (lf 16107044875))) (node (node (node (lf 614411) (lf 1116998268757737512) (lf 614411) (lf 614411)) (node (lf 35737416605737) (lf 8486529217773582450784) (lf 35737416605737) (lf 35737416605737)) (lf 14564384969) (lf 3244315)) (node (node (lf 10537312403) (lf 8855355984270085161004) (lf 10537312403) (lf 10537312403)) (node (lf 1441187619047702560) (lf 8191147077034557440008) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1153045214430691488) (lf 3424613)) (node (node (lf 85837127663780156267462668) (lf 12885639232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 598087) (lf 855785095410728998) (lf 598087) (lf 598087)) (lf 1941613) (lf 12885426187)) (node (node (lf 1876101) (lf 8855446073854818779212) (lf 1876101) (lf 1876101)) (lf 12396716463577138528272) (lf 8121147447) (lf 10469310492)))) (node (node (node (node (lf 1204357) (lf 112160655638556) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 1008922871206723668) (lf 11611234467) (lf 11611234467)) (lf 121510330671253) (lf 761917)) (node (node (lf 81605370723245044590002182) (lf 1035944469373550632) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515669) (lf 8855491124144743727206) (lf 1515669) (lf 1515669)) (lf 6510321749) (lf 3506497)) (node (node (lf 12282159251) (lf 8634112148975479734316) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 792710504929165324) (lf 14161633475) (lf 14161633475)) (lf 1892455) (lf 3219847)) (node (node (lf 6375858207) (lf 8486457146985404858440) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 1071961177267748926) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906480301) (lf 14228185172))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (node (lf 15906218155) (lf 9150639019429028773972) (lf 15906218155) (lf 15906218155)) (lf 122609976631447) (lf 3350935)) (node (node (lf 139277) (lf 1053967664244621352) (lf 139277) (lf 139277)) (node (lf 1515703) (lf 101166881873968) (lf 1515703) (lf 1515703)) (lf 53332690001999) (lf 3244369)) (node (node (lf 14563942549) (lf 116560447045686) (lf 14563942549) (lf 14563942549)) (node (lf 125907840311491) (lf 101165136658454) (lf 125907840311491) (lf 125907840311491)) (lf 6913040425) (lf 10469212171)) (node (node (lf 10625756950164884652048) (lf 125357748158536) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 100344827939107644646129676) (lf 1076488969238724782) (lf 15033171979))) (node (node (node (lf 1237127) (lf 963870381587218472) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 66526426865737) (lf 3326223)) (node (node (lf 1812127763) (lf 9150449846254446313516) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 693629114103578632) (lf 1564735) (lf 1564735)) (lf 12986944728738600517664) (lf 3440987)) (node (node (lf 10671595675) (lf 109964048269376) (lf 10671595675) (lf 10671595675)) (node (lf 8412670172895966150788) (lf 792721500045443104) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8120770601) (lf 1080958476085461003)) (node (node (lf 1368227) (lf 8265105227498765598796) (lf 1368227) (lf 1368227)) (lf 6375989323) (lf 811091) (lf 774704900767809564))) (node (node (node (lf 80999653353768227677749252) (lf 1026930672914726952) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446953) (lf 8855473106447699329120) (lf 62126769446953) (lf 62126769446953)) (lf 14564368585) (lf 3522845)) (node (node (lf 117108525670547) (lf 8855392013067104190508) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 909828288926007304) (lf 106115691389105) (lf 106115691389105)) (lf 15504023779) (lf 3359083)) (node (node (lf 86322065875085) (lf 125357211287616) (lf 86322065875085) (lf 86322065875085)) (node (lf 598085) (lf 972878685722574886) (lf 598085) (lf 598085)) (lf 7315742765) (lf 1008916276754251848)) (node (node (lf 56628540153895) (lf 8855464088253328293964) (lf 56628540153895) (lf 56628540153895)) (lf 6107603027) (lf 16712130743) (lf 94568469331996)))) (node (node (node (node (lf 1335431) (lf 8855392004271011168284) (lf 1335431) (lf 1335431)) (node (lf 15771984035) (lf 8412724220483030745172) (lf 15771984035) (lf 15771984035)) (lf 990909030104334484) (lf 1941725)) (node (node (lf 1695889) (lf 1035945568885194792) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 136354877866086) (lf 105015777091751) (lf 105015777091751)) (lf 6241820701) (lf 3227973)) (node (node (lf 14429905047) (lf 9150638997438796218412) (lf 14429905047) (lf 14429905047)) (node (lf 46734412161093) (lf 828753600833699860) (lf 46734412161093) (lf 46734412161093)) (lf 61029808136231) (lf 3441021)) (node (node (lf 14966595743) (lf 8265105225299742343240) (lf 14966595743) (lf 14966595743)) (node (lf 129206375243971) (lf 999906881764573252) (lf 129206375243971) (lf 129206375243971)) (lf 13503521126143666798638) (lf 1035945571099918422))) (node (node (node (lf 10000375941) (lf 864785690750451752) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 1117010363385856086) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3227913)) (node (node (lf 3288604689) (lf 1053968763756265512) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 828739306377019400) (lf 16711622839) (lf 16711622839)) (lf 123710025162911) (lf 3375445)) (node (node (lf 14564139169) (lf 8486511180285328752694) (lf 14564139169) (lf 14564139169)) (node (lf 112713432342661) (lf 882787995034877974) (lf 112713432342661) (lf 112713432342661)) (lf 8121016393) (lf 116557292929064)) (node (node (lf 12953329823) (lf 8855491107652069310536) (lf 12953329823) (lf 12953329823)) (lf 130305886822541) (lf 925745) (lf 15301927012))) (node (node (node (lf 79791760605864921497911300) (lf 12214255656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 1080989262411497562) (lf 12819226791) (lf 12819226791)) (lf 123709622509781) (lf 3326229)) (node (node (lf 14161191059) (lf 8855337969871575646252) (lf 14161191059) (lf 14161191059)) (node (lf 12953575599) (lf 828753600028393480) (lf 12953575599) (lf 12953575599)) (lf 123710025179297) (lf 3277151)) (node (node (lf 1286173) (lf 8855392024062220468288) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1071957877122252832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133265261609002) (lf 11543085067)) (node (node (lf 15235080355) (lf 1008918473160212556) (lf 15235080355) (lf 15235080355)) (lf 16040845519) (lf 1859795) (lf 954848888546983964))) (node (node (node (lf 95118293082253) (lf 1117002666804314152) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 9150666047623862812768) (lf 132504104607919) (lf 132504104607919)) (lf 16711885001) (lf 3277089)) (node (node (lf 1220741) (lf 9150548925446248644652) (lf 1220741) (lf 1220741)) (node (lf 106115288670369) (lf 882780298453483528) (lf 106115288670369) (lf 106115288670369)) (lf 15772475619) (lf 3285391)) (node (node (lf 720662262378037388) (lf 9150639008433912496192) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5973286921) (lf 972868784883286054) (lf 5973286921) (lf 5973286921)) (lf 7315693645) (lf 13422362635)) (node (node (lf 819750800901554310) (lf 8855491109851092566092) (lf 819750800901554310) (lf 819750800901554310)) (lf 14295916739) (lf 1117028512710705334) (lf 105563585773596))))) (node (node (node (node (node (lf 548869) (lf 9150485866255372320796) (lf 548869) (lf 548869)) (node (lf 3288670247) (lf 136353133035596) (lf 3288670247) (lf 3288670247)) (lf 1744981) (lf 140754200477880)) (node (node (lf 112711552835717) (lf 1053954470104891432) (lf 112711552835717) (lf 112711552835717)) (node (lf 864788446912544912) (lf 126459138850916) (lf 864788446912544912) (lf 864788446912544912)) (lf 104576584825608357357895706) (lf 3440941)) (node (node (lf 14295474325) (lf 11543461932) (lf 14295474325) (lf 14295474325)) (node (lf 1153027619828400288) (lf 828744804203675660) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 8634112179769926238370) (lf 3375481)) (node (node (lf 2214846491) (lf 8265060189303468556360) (lf 2214846491) (lf 2214846491)) (node (lf 13490487432) (lf 999900284157935664) (lf 13490487432) (lf 13490487432)) (lf 15906726093) (lf 13691314252))) (node (node (node (lf 873787397950718084) (lf 1080949679992815644) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11068532865974057410602) (lf 123159530176596) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 48934106488855) (lf 17248952545)) (node (node (lf 1695903) (lf 1026943867054456872) (lf 1695903) (lf 1695903)) (node (lf 135801968320663) (lf 792708309462679560) (lf 135801968320663) (lf 135801968320663)) (lf 14832804045) (lf 3342663)) (node (node (lf 10134659209) (lf 7527172402059630149686) (lf 10134659209) (lf 10134659209)) (node (lf 97926090784102505085681668) (lf 6493974572352735019030) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 130857387704486) (lf 136348502523915)) (node (node (lf 14966579351) (lf 13422510152) (lf 14966579351) (lf 14966579351)) (node (lf 128656686538946) (lf 1071975470918910040) (lf 128656686538946) (lf 128656686538946)) (lf 132507192058031) (lf 125353386082394))) (node (node (node (lf 1613957) (lf 1035922479140667432) (lf 1613957) (lf 1613957)) (node (lf 3154468903) (lf 123159664394326) (lf 3154468903) (lf 3154468903)) (lf 48934106603593) (lf 3195149)) (node (node (lf 11879456909) (lf 15704342568) (lf 11879456909) (lf 11879456909)) (node (lf 12819194011) (lf 666607516339306504) (lf 12819194011) (lf 12819194011)) (lf 1008928926440472734) (lf 3359063)) (node (node (lf 972878685320429704) (lf 8855473083357955145782) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111747289221) (lf 792718201510559770) (lf 117111747289221) (lf 117111747289221)) (lf 7584129065) (lf 131950455947304)) (node (node (lf 123708011454621) (lf 136352864600136) (lf 123708011454621) (lf 123708011454621)) (lf 8707854107422429315212) (lf 140753663541424) (lf 15704580202))) (node (node (node (lf 106507) (lf 1035933474257109032) (lf 106507) (lf 106507)) (node (lf 35737416622121) (lf 15704342618) (lf 35737416622121) (lf 35737416622121)) (lf 136904298930391) (lf 3326231)) (node (node (lf 1220629) (lf 8265060173910305767468) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 828759097586614280) (lf 1581121) (lf 1581121)) (lf 9445746397716005191840) (lf 3490145)) (node (node (lf 51129505521677) (lf 9150548936441364922432) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964805) (lf 7969786164642314584102) (lf 48933166964805) (lf 48933166964805)) (lf 1071986469458690218) (lf 12214255627)) (node (node (lf 1417349) (lf 13690945612) (lf 1417349) (lf 1417349)) (lf 7584096333) (lf 2023543) (lf 1053928081825529884)))) (node (node (node (node (lf 548899) (lf 8412634117704157593628) (lf 548899) (lf 548899)) (node (lf 10994466657705893576714) (lf 8855401042256591503444) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 102762974726246480931749908) (lf 1007723)) (node (node (lf 918828891648401540) (lf 963886874261880872) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 9150666049822886068324) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6241869909) (lf 3350935)) (node (node (lf 10256777031044682629126) (lf 8855464070661142249516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 13624713411) (lf 6494001588452941152268) (lf 13624713411) (lf 13624713411)) (lf 15369789637) (lf 3506553)) (node (node (lf 2080595991) (lf 112163608428616) (lf 2080595991) (lf 2080595991)) (node (lf 58829979623499) (lf 104465953243198) (lf 58829979623499) (lf 58829979623499)) (lf 16175177901) (lf 1035944471588290644))) (node (node (node (lf 1409392645) (lf 8855446047466539712540) (lf 1409392645) (lf 1409392645)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 122610110882003) (lf 3162371)) (node (node (lf 1140957193) (lf 1117015860944044072) (lf 1140957193) (lf 1140957193)) (node (lf 1107986675685179542) (lf 972854493581082636) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1826911) (lf 3490125)) (node (node (lf 12416376969) (lf 9150485880549023481910) (lf 12416376969) (lf 12416376969)) (node (lf 117111478853827) (lf 828753600967917590) (lf 117111478853827) (lf 117111478853827)) (lf 7584145509) (lf 1026906483658555403)) (node (node (lf 53330676293661) (lf 8486529204579442917448) (lf 53330676293661) (lf 53330676293661)) (node (lf 42336231399437) (lf 999910174259494982) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796782) (lf 1035951068658057312))) (node (node (node (lf 319495) (lf 11543085096) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (lf 66526426882121) (lf 3162383)) (node (node (lf 792721505079361672) (lf 100067101294636) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4362575917) (lf 675614715594063880) (lf 4362575917) (lf 4362575917)) (lf 53332690018337) (lf 3342681)) (node (node (lf 85232590831888008332066826) (lf 131953610063926) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 828753601639006240) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8121098313) (lf 954857688062918700)) (node (node (lf 123708011454609) (lf 8855392030659290234956) (lf 123708011454609) (lf 123708011454609)) (lf 778319) (lf 974931) (lf 16643981319))) (node (node (node (lf 1155085) (lf 12885426216) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 8855464099248444571744) (lf 62125695672361) (lf 62125695672361)) (lf 16711885015) (lf 3375389)) (node (node (lf 1220755) (lf 9150503889449974857772) (lf 1220755) (lf 1220755)) (node (lf 11806208975238779502624) (lf 855785093397463048) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 6913040483) (lf 3457381)) (node (node (lf 88521223397525) (lf 8486511185782886891584) (lf 88521223397525) (lf 88521223397525)) (node (lf 4899528713) (lf 882806693175001126) (lf 4899528713) (lf 4899528713)) (lf 7584194667) (lf 918844284206678088)) (node (node (lf 125355869618308) (lf 9150593979034708475980) (lf 125355869618308) (lf 125355869618308)) (lf 12396716473472877395984) (lf 7986667575) (lf 7379472334386467536924)))) (node (node (node (node (lf 1335429) (lf 8265096193911231774748) (lf 1335429) (lf 1335429)) (node (lf 129204227498147) (lf 1026937269984641108) (lf 129204227498147) (lf 129204227498147)) (lf 990910679573217476) (lf 14020074998952721350716)) (node (node (lf 1187975) (lf 1080980466318344232) (lf 1187975) (lf 1187975)) (node (lf 1507476) (lf 128658296356966) (lf 1507476) (lf 1507476)) (lf 6510321741) (lf 3522881)) (node (node (lf 14429642899) (lf 8855473077860397006892) (lf 14429642899) (lf 14429642899)) (node (lf 15235375299) (lf 1071933684510670860) (lf 15235375299) (lf 15235375299)) (lf 7449927751) (lf 3375485)) (node (node (lf 10805829787) (lf 8634031099575349706824) (lf 10805829787) (lf 10805829787)) (node (lf 99740291179273090748661770) (lf 107764488126532) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1957999) (lf 14227767307))) (node (node (node (lf 10000343173) (lf 8855473069064303984668) (lf 10000343173) (lf 10000343173)) (node (lf 11879686285) (lf 128657088397396) (lf 11879686285) (lf 11879686285)) (lf 135804653068439) (lf 3514795)) (node (node (lf 2214731785) (lf 1080989262411497512) (lf 2214731785) (lf 2214731785)) (node (lf 16711622839) (lf 101166881923120) (lf 16711622839) (lf 16711622839)) (lf 53332690001951) (lf 3260753)) (node (node (lf 14563844233) (lf 8855401025763917086774) (lf 14563844233) (lf 14563844233)) (node (lf 125908377182403) (lf 972878684648833046) (lf 125908377182403) (lf 125908377182403)) (lf 8121098343) (lf 94567060045864)) (node (node (lf 10625756967207516225552) (lf 8855473093253559795784) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 121509793849541) (lf 1974385) (lf 1080989262411497479))) (node (node (node (lf 1368199) (lf 1026920777309929512) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 66526963769417) (lf 3178773)) (node (node (lf 5570224147) (lf 105564659515436) (lf 5570224147) (lf 5570224147)) (node (lf 35738356211759) (lf 828750301493461000) (lf 35738356211759) (lf 35738356211759)) (lf 123710025212121) (lf 3473755)) (node (node (lf 10537361555) (lf 112163071557696) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172896167501956) (lf 8191147090228696973344) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1925227) (lf 1116987274648551468)) (node (node (lf 1400995) (lf 8855401037858544992332) (lf 1400995) (lf 1400995)) (lf 6375989319) (lf 111830139851395718072385586) (lf 864776894657396764))) (node (node (node (lf 81000833945388945089052676) (lf 1035937872303685672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491159056) (lf 9150621011627589025888) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 16711885013) (lf 3178785)) (node (node (lf 14295408787) (lf 116559775957036) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389089) (lf 972878683709308936) (lf 106115691389089) (lf 106115691389089)) (lf 15772459235) (lf 3441003)) (node (node (lf 121506572230805) (lf 8855473088855513284672) (lf 121506572230805) (lf 121506572230805)) (node (lf 4899512329) (lf 999900283486847014) (lf 4899512329) (lf 4899512329)) (lf 7584194661) (lf 1053952273028038728)) (node (node (lf 88859811084653856798556166) (lf 9150611993433217990732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107619411) (lf 16577781975) (lf 7379562406379015110684)))) (node (node (node (node (lf 1597575) (lf 9150539909450900865052) (lf 1597575) (lf 1597575)) (node (lf 1053937981860438178) (lf 8486511196778003169364) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 990910679573102740) (lf 17181802716)) (node (node (lf 1302663) (lf 1053959967663112232) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 9150666053121420951658) (lf 135802505339063) (lf 135802505339063)) (lf 6241755165) (lf 3162439)) (node (node (lf 118208171532435) (lf 128654404042796) (lf 118208171532435) (lf 118208171532435)) (node (lf 55530505183301) (lf 792714902975676436) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 3473789)) (node (node (lf 10671579287) (lf 8634040106774604464200) (lf 10671579287) (lf 10671579287)) (node (lf 113263389532354) (lf 118759604551750) (lf 113263389532354) (lf 113263389532354)) (lf 132507192090855) (lf 1080981567373705302))) (node (node (node (lf 1155205) (lf 900814488306286632) (lf 1155205) (lf 1155205)) (node (lf 3288719403) (lf 8412724221582542372950) (lf 3288719403) (lf 3288719403)) (lf 1108004270019068054) (lf 3260681)) (node (node (lf 270353) (lf 1080990361923141672) (lf 270353) (lf 270353)) (node (lf 1581241) (lf 630578719320277000) (lf 1581241) (lf 1581241)) (lf 123160269340878) (lf 3391829)) (node (node (lf 14564139145) (lf 123157516910646) (lf 14564139145) (lf 14564139145)) (node (lf 125908377215173) (lf 7453367393773962166294) (lf 125908377215173) (lf 125908377215173)) (lf 8121016361) (lf 117656804573224)) (node (node (lf 15100813471) (lf 9150639012831959007304) (lf 15100813471) (lf 15100813471)) (lf 1062970472097464516) (lf 140753663541484) (lf 15301640203))) (node (node (node (lf 9740205152083120300038) (lf 918839882200645672) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040452263) (lf 15301640282) (lf 16040452263) (lf 16040452263)) (lf 119311441764553) (lf 3162391)) (node (node (lf 10403111059) (lf 9150485875051465343020) (lf 10403111059) (lf 10403111059)) (node (lf 12953575583) (lf 747672309632122888) (lf 12953575583) (lf 12953575583)) (lf 141302345490593) (lf 3318163)) (node (node (lf 18143888236565) (lf 116561118134336) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217821735768226848774) (lf 972865486348402720) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 109412288167125515646877738) (lf 954863185621057590)) (node (node (lf 15235113123) (lf 1026932871938129996) (lf 15235113123) (lf 15235113123)) (lf 130856783569098) (lf 16510632146) (lf 963856087935942684))) (node (node (node (lf 112710479126669) (lf 13422362664) (lf 112710479126669) (lf 112710479126669)) (node (lf 106114751766673) (lf 131956428636256) (lf 106114751766673) (lf 106114751766673)) (lf 9150593986187843240136) (lf 3326241)) (node (node (lf 14295408773) (lf 1026915279752085548) (lf 14295408773) (lf 14295408773)) (node (lf 141300197630113) (lf 972852292208869384) (lf 141300197630113) (lf 141300197630113)) (lf 15504007363) (lf 3309935)) (node (node (lf 990879889489084564) (lf 128655746220096) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 598025) (lf 8781559997477323096102) (lf 598025) (lf 598025)) (lf 7315693613) (lf 954875280248963148)) (node (node (lf 1035923583015338118) (lf 9150639015030982262860) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14295916691) (lf 2039929) (lf 7527172387765978988572))))))
set_option maxRecDepth 524288 in
private def p21876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234e04784ab02fd1fc62c3861e8e4b2ff428647238cae03a21dec6170d2e0bb211cc03f04720ef4047472183221aa238dc5bb07a20fb238cc26105c91c56310860c8e27019c630470d818232b2261c0fd09851c1605d8ca08ca30f3c3284277848609da1b0c3d506c101d603380748e0706246474701879a325a37fc06719310176025805c80b7012c02d405f8096017a2afc60f0abd1576307855c8ab7183c2ad44878c22121a241c611090514362f1850c829b01a40a6407980ce01e20a7c069029d0546034815086bb01441ae439780da0e5a1adc05106b50d7e028835e83ef013c0fb4113809a044a087c04d021d04460268110872b01b41ca407780ce01da03dc06700f5103e2f2840e881b179420644898c221222242c61109091bf63088bc48817179420546f991a61fc2376c70d0dd91ba638d87188d0b1c6c34246718e3619c2365c7050d951aa6389870280231c4c00846998e261aa234bc6990d2d1a2e34c868a8ceb1a6433a46e78dd21b9a36cc6e90db11b1637486c48d5f1ba435746738dd219ca37ac7010df11bbe38086ee8dc31c9437a468f8d1e1b82367c68f0d9d1aee34786ba8dbf1b7c37f46dd8dfa1b72366c6fd0d9919f637e867c8d371c5434d46178e46185a38fc7210c2d1c6638c86168e2f1c5c30b471d8e3e185a317c71d0c2d0046317801098e7015c6394c7f8c2231fa623c5f3188d07f602b81fc8403015c10041ff80ae07fa101c0570405048e02a812280cb014c0324cc78be230f25f2c03917c933162c8861e9987140c01346898e021a22660c62b179532fe2f98604997b18ac5e64cbb833a132265cc5890475324e09382968cd31c4c334464f80460d5204ac0951926193a65bc1d503dd32d608d843e9967096c2da4cb180a600e40324c6198c201e2657c0cb0155196e37e865a995b0dbc655c5bb07d918d61e98634995316644654c958d3e18e231ac04b00da18d464a466b8cd61a82355c7150d55329e14180aa994b01040464ca38096328a346c0950d1a043a651c05b000e0d6a650c37707d5327e63481b6993b1ac41f54c9b813a0a32648cc91074d32660148078992b0f2c025830d1929325e0258c9586de0d72649c7130d620fb2648c01f0155323e025810e97bf13445ef4c8d8c7a1ad2381c64f0129175e38d87030bad322e15a82ac84ef0ba413b465189a20fba318c011012a19443184c8984aa16d234ec7050d391a9e34786a698c3318404a4bdf812a0fbc5ef864e990f09542df4c7598ea0bca642c0c7050d320e1988bd880eb012c057807500b6320631e864898ff12341fb84b10909314602b8c50841f01ac1074c7d859e09b41794c7b8d761a3c3264c79818e08dc1434c67818e08dc6334c77839a13b263ac70b0d2531ce12881fc98e3185c384871b0e3131be15f82968c6f18dc3624c5184a2314260acc1509a91b4e38d86d28e171c3438546bf8e361afa636c0f9052d31ae15f83048cb3196438a863a8d070f74262465581861952108c211012a194434146818e0a1a02634c67b0c7b1c1431e46478e2a191a633c03f0115319638a868298c7025403b8c618c9e1c4c3224c5f8082023a32ac035011518d635380950c6a1952329c65301291a8e38286a286c30c3421583608cc71c14331468d8cc61c1432946338c661a3232fc7130cbd317609882968cd71c54335469f8e261a7a328c7150ca1316e33b81b498b302641434c578e2a196262ac03d0115314e02b825d18a307540fe4c4f856e181a626c05704ba07540ff4c4b867231262538416988f118430441dd83ba177a31bc6370e1d311608e82ae988701fc1e44c4181f2050a61fc5f5056e182261ec6210c0930ee30a82ec9873047421f4c3797f6009a61ac1d7007e07ba619c0f9185930c61fd8c26985f06a41724c2d85860a5a615c0fb02fd30a61fd8463184f12a4612c0fb0831308e15f8c2182020a5a300c5e10c011b462f9846f0c4a0b0430446c18e1a1b02337c6d10e4a19ba35ec6bd183f1c943684c1d819a0a1a363c7250d8d306e142827d0155141e01080230a0d306612b821e982f129c2c88345077d3056385870d0dc9304e289861d082d304600a8023069d303e0eb82cc981b0b2c1668c0b83ae302612c821e96bf0dec1b68b5e980f0dec1b68afe980b188c3064c03813202742624001800e001400083cd06d6109c1ad810f18031a94332c6fd0cc92ffe051802697fb185c376870d0e392fee0ec85de97f30f641d34bf78b7e172412a8bf587ba02aa5f9c4a3078910f62ec85dd08792fc60ce84c097df18943064bed8be2182a189c3110626177a5f5c4a307912fa604b809f03a12f9e05281d097cb014c065806497c70fac5f0c69f17bf1c4c35844c381de0784013444184aa16ca21dc4410bb610ea25fc4c3014e12fa5eec40108062f625edc61705d61c6438d869097b307b40f2802697af12ac30f4bd589062f4e30b86d10e4a1c5a5e8c227179f185c34487010e3d2f362ca8bcb8946187a5e4c5db033e06841564bc78c2212441c78488978b12342424bc38c460af45e0c47b0c112efe071815a948717742ed85290a46097c0fe4a0f941e288c2248a42941f11342298a0e977b17842f6860091a70b4416988d28fe31fe416787f097770ff41ff8026977315d44624bb7891a184425883f709052ed61f283e913dd) (ReplayFast.packedGroup 6 0x2e7c1bb8dff17551e3e31586270f1e0dbc662837d17111e3e1b7878f040a1d2a700c4db1bd60a546fe4dff9bfe04cc2764dff803e004c20a84a3069d37f60298af306d62bda6fdc58f0c3d2e860c481b689b72e846f5805309b604e457c4cc58142025c14644db9bd61d7c5d08dfb06c6014c26b84db06ca04e42398cc515e137ee5d08dfb1bd536662478d9897431d7c6f583631742135c26d813908e633143b14ba186de04e45d04cc5803e004c1a98cc5069d37ee029813915e51e3e02b878f16f937ae0298deb1bf30dfc5634deb86de37aa564c36b159137de35286a30cca194c004810e8ed3131421d47318bba176421f452b8e6206bc3b445278a5617642934df5894e34926f9c37f15e534ce1fd84a71a6537c62ca808907911d7e051809f098a1d7a6f7c30d0729361e0c78d869bdb1d8c5794deb80a60db45634de7892a135239ccde70ebe1ce4051809f08de131a6f3c77b08fa1ce26f2c1ab028136ce2c58512865300b402d83290d3618ea6c7c281060d1d8e1b78377172d0aee2fa82bb1b651d7e029836d06fe2c0239ccde30e711d061f9840a8e731ce41618ba48e730154029875f0e82378c21d873f08960e2c39c473b87ce1cea3afcdeb0582189430485f11b1e37a46118de71bca1d8c222875e9bd7015402982c3028e051407c8be89bd317d415b8dda9bcf015c6f18b768f5f09d4179436986160da23c7c05700a60dac1be8ade8ebf1e3c0fa875e8ec71d8c0fa87ae9bcb1e743b081f50e7d378e051809f098937865d0851d1751377e11782869bbb2b0c1048b1a9bb7015c02a82ae9bb313d42944ca38c7e1a941b78ca28ac715842b185229baf0c2c1b3835a97fb0fac5fe86b49bab027404d85b49ba70ee46e8c30f073d054624081508b8f100418b85de8b87170c30c85c68daf030c032466f8dea1b5a0b5c66f02d5373e1fd8dcd8bf6177a6e5c3fd06a1372625284e89b8f0ad414b4d65833635926e2c4f50a25370e35786f09a77144c0238d3a9b8317ec21c4dbf8b2a022411d4dbd86620d0c013464f802a193a6ddc57f059e36e6136822c9b6f0104049455996c22dcc2ac8b789b6b17c46d9c6250c0d36c619f838896632cc45b1829b170536be251862b0fe12c261d683ab1611359e6b384d49b5b11cc2764dab839a0c1a6d4c1cd0609369e24d8d9a9b4b162c30f4da389560f1268ccd1909a9368623884169b3f17dc21f4d9d894211746924d9b9a0618ba241c38f090536661fa840c9b2f0e3c2af4d958dea157263bc62b18ed364e5f28306990300a402d8c810dfd364607c817c9b1f17cc3044d1d9a3a18ba69ccd390815363612b81db03fd31ce0668d8b03aa31cc2fc8251050e0bec14b81250559362e1288d8883bf177c0ef82cc8dc72edc22684b10da61b8c26a4d8983aa07fa6c3c0d5041d361603683d50d5108c60638231011d360e066819b01553606066819d015535fe1bb8b9a9afb160c2b249b78a92150c4db4d7b8a6e14f429889b09af3123c1fa8484984b129422e83fb184935de278850c9aeb2ef41678c709ae70b3c1388bda99e733cc1ad465981d2196402d46cf88b61b3c3214d7180520eb403b4d6f89020e520a6c18f01aa05326b6c253050d35ae12982e49ad332341f64d678dce1c7a6b2c25901551a362c38566841f013434641d383a6083a6b1c047004d358627f8d5f8bf2177a6aec09d013616c26adc27f0b2a3566040823a9aaf067c06f81229aab0b546a9c20d05910a3e063808e85130a3c04d82889aa30b6c1644d4f895602240c24c0588f630126a6c3f3088a10326a5c2c306093526250861e9a8f128420b4d458c42181a6a1c25905c935062c1861e9a7f188430f43578b1617221a6c34d00320d5a69ec041077234ee187834e9a731b1438f4d378c46187a69ac48d09a934ce1a2841c9a6317ec1564d2f87f6106a696c33f083d34ae31384ec9a531c7437a855e9a4f1774289804706220d3a692c3fb0831348e2fd811d0559348610c82cc9a3f13dc2b246738ce61c7a609c33f18253476360840c9a3718a430f4d198dc61b9435f870b081a173c3004d17820a107268ac4fb09f2009a684c4991a11329e13d8ca699fb123c67e4d138e162ef2688c2710451343e10c85669a1b08641644d0b83ae087a684c06900ce341e16881af02d5341663f86d51a071c2c3004d0189e2157a67fc62b0c3d33f61fa848899f703140554cf987460e9c1878bea8227013421583611802044a67bc4fd0ac90ebe05983af006201e267ac4a503090da6016836906ba33ce64a805a878f16541e344eb88f21396275861b09c933c65f78c0503a133be05a8031076201e264cc585193133b60d484c6998714146614baf879e0f345d74ceb8952187a674c313069d0bfe17f861e99cf0a2c314830499cb0f3c3544ce380aa06940554ce180520ddc1d8805b19bf320403b4cdd8b0e15aa66dc4f70a25336612a8286849309243294cd78b1a187a66ac2df0155334e2c68bd699a306a45fa4c4b88be0fec6254ccf89a60faa666c30b06b5332e2d080aa999303640914cad808e0d3a650c31306a507de24d8616801f07dc007835c854b0a942ef4bf584c22fd264cc4f70ad5325e2c1856a991f0ec403b4c6189a606d262dcbfb03dd1b7e3548c5a8b3b1b7c2ce4bfd8c7a017238dc0b906fa1c6a5e2c30b06b9)) (q (ReplayFast.packedGroup 6 0x11f45f64e8b8c223a2a757c6e90d220bca32ac655070d3ab616a8bda91d723ac4fe8581123523ae2bc857b11d52436756857b0aee2432756ca890afe246a755c91f0afe2a320b4c49902d1277e24b848d13bd296652c8491091a27ba52cca59092e2792754c5f90a02177a742ce8501b60b32753c4a7010a0d1c1e44c09859a30241654ea5982a1802751c54b0fd93a862c58dc49d3f17dc2ef4e9d85c20b2274dc475083120c61ed85c2901f20c424b8499101d27a62a5886e8fc3127c3f0483193d2127c4154815902a27c424f8830902b125c24c88149ceb162c73a4e99943612444e94e2b8b1e38aa74bc2e505913a561fa8e9387e628f2621c4ab18853a460fe852c9d1f0c8c69c4e8d891e126c4f34e8b87ea34e2744c2cf0e3d2776247849b092a2772743c48f092a296a742c2cd1cba056a741c3db0b7d3a0625184e29a0308346804e7f88fa183273ec54b1131321e64385c8991332242e44cbf88de32fa69cc5e51a7139ee037822c9b870ed46e1850c812700fc0494e798ae61794738ce710c5d39de0fa8b129ceb18842df4e738a4e170c6fe8c50947f11242298a3e91d315c44744e718dda381a737c2db059527ce4f9857f0afa23aa4f9c90d0b0227ca474c5750ae623a2736cbcf04552036039871f0d5e0ed2405c80d1cda202c24b88169cdb126424f89ca901b126c24a849d101939ae01f808c903f207c24f89d0877b06bc1de4e698ae615c44fb4e67835e31d2732c3db0b89398e2fb85229cc3056c1664e5f92762ef453548218892208272ec2e305912ffe16481a102b5038e18a80e317fe0e9a72dc125087539662aa853d1165395e05382e49a2f129c1a38d168ef7006c3bd4e5580361de2710c5eb1c41173600f85cc9ca710040134c7598ea1802680c5711a01394608e8e0e8de3152c46345d5837202aa2e6c0a3074d10e62fb84388b971b14378455f8baa172c2e6855f0cde12222eac7171a52307c2ea4bd397a633f2727c403004d393619d8dc49c970c6c2894e49855a067e0cf80df02b5391e2248d9a9c8b171c1d34e3f89ea38fa721c5f308d610e2720c2e3055938fe2f885229323113422b89909c7b009c71dc4030bbd38e61fa8cfd0d7b1af42054e37818202526bfcd7f15ed38d631384e89c17382c0a34e338b3228ca718c047079138be2288445133d0cf619e83c89c5b0cec1c34e2b85022b7a1a4c349079134a63078d289c5315dc30b4e2784b6170a0b4c1af02d128362258a0c934311442298445134138960cb81d09c4715bc2b888329c4311346cd4bfd81762ff25cbc0bb172d328e05d8ca29c3f02dc0da41138326044a386c3d10e1918d605d863485fb033417e4e078ae2381a0a8c19102a126de29889b6991f02d46474d8384a6360a70ec6270b91386e2c685c899c302d46704651817e194213bc0bd04ed0d86028836080eb00a403a4da18942368270cc1a302b519866ce8660960300bc5804df1895637c26c7c6291b1d35de2b88d769a9b12546a646ff815e1bfa68fc5851a3d385e07c8dc68daf00d436b45d58baa122270ac47109c537260e38dc89c2707540fe4e1188be105a707c46d08750946128820285fb0bf40e8420183aa0802706c63900b5382e66481489c130f740d484c49c0f0c8c6bb4e059c0a381c2bc857713e5381e7028a890afa27f2702c56f0ae615c44fa4e0389421062700c0cd09c933162a28cc49bff151429c854f150937f62fc84f50a4537e66fc85370aa221da6fcc87d0a7626e2603c37f180d37ae065828c9af70b341178c0c99af33144d9855110e933162a9854f1171319629785450a8626e260cc9b31af626ba5fac05301862fd25cbc37d09a60fba57fc1d703dd2b96280802695bf18a42e24ad983b6306256ac6210586181a55fc4a50c4e37ea2d7c1a505c916b62d680a90b5d1e66020808a8f171e643c5844d0f111e6622984490f311d7e25581848e73129c20e4695891e0fd4205401b86da006a330c0a3013e01543b444db85861e82123c6e70d29074e02a814482c7064c215810e82bf09c416782f280370dfc02984db15e61ce457f8ad902c6132c0298055159e0624068810f0cc619ec04f801b017e06d40ae815f02b62b520b1c05300aa2b3c26d8af30e722bfc56c818901a2043c331867b017e091c0da815d02c6074c55f424789a21d7a0e9c053012e004c045822103a62e5c57241d380a60154567818901a2043c3308c6500ae2b7c12381d29603058c5804b97812e004c590c23301152c06058807695ff014c1bd813d15fd0ac62fd82b08e73014c02a8acf08421ce457f84251602028c04f84c88e731ce4239847b0e722e5c3138b210946335a590c363003e004c1a78b20972f2e5c2aa854f0e8d2e5e3e485530e911ce60298af300aa2b3c39c8aff027a2b645cb84d10f652e5e02984210146027c2638b008e731094225844f0e721ec2590c05315fb0db41ba8afc95e30d94578478f8bee14a226dc36d09b6014c6fc44db89b604e43c74ac589621e8a26dc4db1642014c3c7805506de2b14566813508562b5c26887b308d21e8a590c0531be52b265648af306f22e5a564c37106ce2bc2563c5eb0c011e3e3c78295158d1cfe21582050e7d2b1e563836f06fa2c82563c05315922b1a3c7cdfd06de0df45cf44db9c020dbc6f5875f09b638043c7837d06c6) (q (ReplayFast.packedGroup 6 0x178c30b868b045a01bc38e86ef1aee0c6c1e0490d921a15bc2ba8571121d1576278855c83bf077c6044c838d161bca50bc495091a285a4f5c3211d152676308860f14c525c638e84f11b2925a619c89e091ff0f6426048f392d20b3c47f476f983e31fa37ac38f06461a543b786c302961bd468082cc889f0c8c22748e986463a2a473c8e913e5217630785751d111e1e2f58d048eb709b430b8bdb0d160b546a982268e3f10045ec45e984e209bc43045cd84ea23421a4c69118f9038e38f80e309560cec2c885cd0f0e038e2f4871f01c61ecc3ad40e381c626742f483490bc2289c53f885d120225c242ec90b14f6239c4c98271059e1c5c60f8e3902963ab416545e98e3e17a4255833b0b2217342f487879d7a0d242ff89010c5917a61a4871f01c626742f487870f8e1d6a3c3c99311d628dc48f84530f0e24044bf47878bc235d470b894a8bd3038c1a4871f10ba1d6c606814b0f521e1c3ca838f08a627243b786d50636340c75085e90f852176071899d0692264c475885d1436241c22988f3120225b2479c5e111e52176071899d0692264c42e88e39db2274a42ec90108a623ac2f088e310ba23c44ab8d751c2e24ca42ec4531c2e30340a589c90daa340c2f6855110b9238e4758a051246260c1678717183e238c4e44349927e0d244c8cc3315010d261a48901857e31b21a4c71f120212ac19d8ebd069216444c8862d0b9b0efc2e6875a93233034289815702aa13e476d4901891a264c0718a01186626144928a3b059e179438b8c1f11c627aa3adc1ed132230346d9815719051c7e3ad871f13821554463475b8e3e30cc551471f8e3e24044d38a5b0eb63af431483e914d11d6e4f383e70eb629a249fcc3314d52406619871f1b7224fc4808ebd0c5227c472583e911953b8620085de9c973af4314855513e321fc2a889c4927f30cc38f8db901c6392c4f889ad144e0e3c18e84550d2a1dbc362814b0e1e39bc5de893e9c97038c619871f1b72392c3ad83e31dc13b661f38a389c97266c4c7845307ce2714314858b0c3e30340bb814b052e272415986d51a2624c26dcca81138e0f8c5038ebd0c5224d61f48aa48eb718a42c5861f181a05dc637471f8eb61c7c76c89ac8eb71d6c38f80e31db2266a3adc71f0eb63b644e0475b98661c7c75e862d13261d6c76c89a68eb724d42ba875b1c9524d624a893508a636e476cc01b1c971644606815703da2644289833517b136e62f28ed90c5e3a2c681831b0bd23a844dd4935892a17942c884ab130a271c4928451059e3a2c30b831b0d160f240378db9119924261c6831b077d1c7e071871f144e1c7c4738c331502242c4b882cf1211239662b86a091c7052c606471f81c6267461989930e3e238c51d88f71336257c2f084571aea385c49a471f8bca038c4ce8c3313261c7c4728a6b12da269c483845711e735d470b893a8e3f038c0f68c0d1dc6162c0a5899d1326280447984510e3e255c4788787059e26447258e8a9dc730340a5899d13263b8c772c9e707c6269a771c8eb11e61c7c770c3e9140923ce2f28ed911e6263a76fc2b7052d3b6e0f28edb17b13b7660f84849db737a43bb4ed992aa0b3c4704777804e1ddc0508e9691e723cc38b8c1f13911c7e1fa85e507520c74228840b0ede1b14500838f0e3e25fc167891e9da725b4167890691e723cc4e042c5858a2fba768c04103053b2e15e860a9a870b346a182ca9d6b166453c4e4783aa14a271cc9f11392296a522c4f51cc5289612f81fc942b173c6cd49dd83ae3b0a4e6c5eb1c8d26764ee899c91e7114418e8e8a91c7238c2c0857311e5238e4e6857511c51bf61fa86fc941305fc0c180c5011d0ac608e82b093d733f4503838f1545272e470853d123127261fa8bc69343005c012834e933b267424b848d139126764e584911429265627a8d5e9327183c75a490993ba26b452d899308aa3a2a480c8b10aaa26b2472c9010ae615d447248e7921215cc2ba88e6921327ac2c089089293252429e853f10e5264e4f8831d1359264627d84f91da125264ca855511290d262558591010a0d223bcca2708ae266a296c5f7098a0f74296477384da0baa227c3f31a71112e22789a11322112a3b7c48f1c71113e22787730edd1dde7698ed0889f2824512844f13251dce224845513391dbe4d584471489112e508844b13311b8e2f685e91291038e61980e306960cfc19b83450952041c14b81e51d963b440d5801b0ede04f43bb87750ef21dcc24b8d25071e1b8c3b84ed78bc2366a76ac6190a253b4e050821e982f066c0bf40e381c612a407d841f083a0ff41ff81ed18422f6409e8097011e0612071c4a9182e07940f68107181a038c20e4ed1804e3b3e0ab8c089d9b027426048fd920a31fc47e4eb984e23ae2765c18502fe317c0ab8097004d3b260e181850186050a763c0a9013a0a2a762c6110c1e2992761c24f043d359e162860c940328042b98c2b8aea23c2500c91f0b022802476c6110e2e307c25484b118fe359c0a581ab185523ae47585730aea15bc4764ec19d8215cc2ba88ee9d8324742c089fe93c312a407d8475083d2406480858113c13afe0d482ca9c9b16447264ebd8b222f5a75dc25f0b613ae6343869305d60bcc16a81ab05920614106806f04513ade16a81ab05dd3ad63088a669d672a341918a009d63) (ReplayFast.packedGroup 6 0x38e24280e30a86248a071c4850eee00440ef848510ba038c22184a5127e139414984af142212ec30c8d43029603e447981ef004a07640eb83a705920efc38c831b0a620c946bb854b0a4a22f2192c90d0022129437586ed183e0c946bc895f123628e2292c5f70a49217622189328abb355c0a144858aba077c2218011127e30cc2728a3b095e28446a18aa3029624942f18a6b091e0fd424286d910ba261249fc1c5002124ce008893f09ca284426480a9126524fe00884a50376350c0b8893301521324271861919f20f12499c2e5123f342c164491d8bda253a48dc2cf1d71240e04d809905c9239e1ed8c9083bf24040ef486b8a662a623bbc5490a96150c43d41df83be385c2aec107181a055471c8011184a12942ae8e03083e21ac1fe80470eed21ae00881c509c91dde26487770152075c74b455d88e600420efc9010aba077c51b80110c4e334c4f9891f12fe0b3c7468a671d663a2a0efc55d03be21ac008862719a6239c49985710c1e178c16788e91206123c745862f06360c8468185eb131e1bd44ed4903859e279c474c5710936381a473c0110c4e334c473896c90d715740ef801112be286c47b862719a63a64167862719a613c42b8860f0bc6217436c89d3071e34a410682cd0296285424446f588ca0e0a2aec90d03be21ac2ae8e8d123a150c37a89fd123623a453146f592061bd4502490393c6240c1678e069267241c37a88f0923b25b44bf88e78dea255a435c55d10d6123c2a18a6890d7150c5508543124621ac2a189930bc6004442e82cf0db218bc5348e8b1a060c6c2f58c0d12d6295423289e890d7150c4c1475f8a9621aa2aec5431471119e191893e889f11e4695429388ca13b20efc2930aba239c233875f089e247453283f503be3b144b18932889f0a4c2ae8467089e1d7e1498a3b08cf0044252862308ce1af60e284ec8abb0a4c619855c83bf29941fa848f002218ac0e384a51b9213b4257842f086211940ef89bf02961af22aec9011d8a15742f1801114761d7c48e897d14ca0b3c24787171d16307c18d8321137e119460689e987ea123c252814b090a33f4257838d09ca05c41e0475f8022279451d8a6b07ea1d7a227ca6b0dea281a149c9e911ce30cc4808ec51476258c14986fd1d8a281c37a893312390a4e149844e91d30b3c47449e9986627a2508c1551d7d27a648089e894173b7438b49e993d22a8a4f5c0111323189c4c849e98022295c51d83f30ebe27963138cd29323129430f475f924a26141678ec50aba178c00884a5154a09c4535848f10ba1ba436286d90d221034073875f0296340424446bd86421af4242496b9306248c4e282cf13d5259e04e84c892c7258c247849113a1258e50c849b13c924fe190898c926728d44be89ff059e3a3a227ca3d089e27923afc2cb1d6e05fa37ec3f507ee2842071c103010a07143af40118022038c37e8a70921319bc5e346fd81c6004437e8a8c91e7314c56c82c88dfb240447986fd185200440718a168dfb1bf461488f28dfb1bf400880e30c1e244c2ba8e17121225142f685e11b36114c517490992ea0b3c48948f38022038c479848d14bd23ce37e860f0022038c606814b11e6242447c8a4a921315d44894905889a282a47cc5e11c4123ce47985d712c60b3c47c46fd80221bf247ec62918360c1a243c55b0cde121a476c5f70bbe233e27f8ae48f0f112452342919d52009a008c29100221d662a588b08e470ccc20e471d808e0d441c9c02503dd0a464c8801180220a44606814b0726175c61486ef8a96228a2ebc44d0f0d0e4e14883258a962292177cd77071e1bac60f84868523041c14b82bf18663034762855d0296178c1488a6512fa247424682cf0e2e307c63f8c2914a10a466198291091a29aa149c96b059e2412148cc33020e30340a5893f09e23b142ae84a90bc630a414982910886107c18d850d0dd61bbc60f871d18fe0b3c4b34293985223f442686d50a9a1bb446f850d06362782148cc290bc6261452b82cf11d9004648082ef01c639f46ca8e1708a6264c2f08011123e25fc4a58eab1ae9004622989930bc215c4606814b00221c5c3178c1f0a86381c689893b1266253c7458cfd095616344844011981a052c2788453132617840ae8ed307ea27a416787590eba233c2f68bbd1a061c2436a86bf0bae33f4206869505220a4c1c9832500221c8a631c2e504c2097429342ef85de1bf661980e315250bbe6198a8112020bba370c40109fe3a7a177cc330aba385c1774597880235822aec57f0ae22472177cc33124a30cc73d895115463b1474482cb0592052c10684950bc605743e787d3130a29ac167885d1cf2157c30b871d0db20e4434586ef0dfa12cc17782d70456089c6bb80b30062318a177c5e3092a261416787170dc215742cb86170d16089c13182ee9d130b54606815505ca098412982ef892a261453582cf1cf2281c17785c315493a1e3148cd29cf730cc51d42ef8bc618442bf8495059e1ba4348827105de09c42bf84950bc60b3c38e86890c5e1b041fa81ab09a615fc20680e71cf61d7a738c5310a9622a2703c5e30c1e39c22e5c5cb1c0d39e63078e789c973a1c5134e3980423b3a6dcceb514fd27ce2b68bd713e5365624a848d1435354e3108c4f8bea313a61ec5f308d630f2682c46b0c1534061c68271059e)))) (q (q (ReplayFast.packedGroup 6 0x22e4464852f118122ce76c88bf116e14dc45948bf8a62150c45f4ed98a7e152c2a88a8295332a64547853b15092a6629a854715313b4e2a68a8e9d9f082c02f4eb984c216c2177c49105dd3ade06a810e9d6b152c3f4414f81aa053a759c3d91ba13ab6014805a925317b42f589289b5b12846d64c61802a008c1a84257817e31820edc1db04ae07f2514ca6d1452114c5424eab996e3aa61598ea580860a5a74dc25519361102667c36b199d37ce2c28df29d33097c1014e97823a051a69ac4b11a693a4e31b8ac69d1f0f2c1f64d058be63412746ce8b004d385625086271c293a2e07782969d130b0c73fc6211cfd39f627f8528844f0ad411389e49cf7040423a841a9cf3041c14b4e6587b20e7a72fc0f91d9139565dd84169c9739942d085649c77100c21f4e3985660a5a710c0471589279615a89e492e3178c4b84a8b8b1e346a443c579110d27fe545857d13fd387e10d8213002132ae0608caa9c0f05d40ad4dd7879a109c6eb4df787a60c341ad4b57899e063470f440986160d9c2048326964f2d5c5aa842b164d37ce27b85669bdf2dd414d8b909b9b13f46874dc98356050a1fcc0d107f210b26e0c5fb0f45369e5ca851d171d368e2b083a09b3712a407d8e9a836702dc0d98c6900b5365619f8db29b0f12542298ea49af31c2435f87409aeb17e46ed4d0f8b12343a69ec58b19f30cfc6e247b188421e2c3c984450f610e8e1d1858d19f105a6168816899470f346514ac3895e2b0a573c58315cd2fd60d48bf4978717d45e143c3809a37da1e0c3c30c3a0f02679c377005a016a002cca306de1994381800d000a33ca698c039186d344e236838a9a0309d45ed434f808a0d3a66ac4731c05334e12a8d8089ab06bc24c84d4991332242df4c9199222a7c2bc89fe992315bc2b98a02991f0104022817c990b029405385b098ff0f542408dee8ee3176c07240ed804e03b40ab84030ee13166061808e988b13e419b8512984b14842ef4bf987ea103a5f9c5f90a51044e0f48112975f125c47c415389522eec0a9802694a303740c14775804e055c1654771822e03921ccc5fb1dc10d2e165819b1a85089e0ea898282270d2c22182270b160e640838d251322044c72a801b0eea11343b843998696110c1cc8451069525fe1ac8a5686970d2c2c5899086971dec4bf8113844e041c5d78b69022606141a581e514a204f43bc4baf96d210741ff8bd896d30cdc1fe841c95cf167c2b3412d882604b24bfc227022625fc72a801115ce3a842cf81ed03ca347c5708ac495cf23344e3854115392b962fb8e3a95c737542e1497f80221dec113858b09ee044c57081ed0a26079418d8ac5004e0f1418985e712fe1802570c15701e6060a532c09701420a1a50cc5550a7a230a4e5c0a915c125ae12782550acd252669d8d1e844f186c1138356927f029462c46879baa3362113c901044e094c50c8286844f2404255848b094a00442548e170592083427b82630b162b8c68f859f1a4e144c2ef831b0bce11444b5893f0d0e299430087091396252435f82cf0d2a089c2c089e694cb24945038a3b14ca29aa571c4f70b1634ea570c09d050d2b660188c8e958b0c3c01341139202044a561c3d5175d298e18a839e8227044c531471f8e3e3732531c58b1322144c0f484f70021285e1678a168e3f25f438f4a199c2e240a3b9c2cf0ee5259e04c896693d303e40a249e5823a260c69889db84ba07fa2dac2610b6921762158d868dfb2a044ed8a06856312ac1ce83be85431bf47498a188227044c19b83450952162c4c8804103d2004462f84f7012e02741cf856b043a041c5ec8bbb025a1de20a9c77901ea04b60ab80e5025a05fa089c58b132234f40898153046600442cf8d1e82a7162c69e8991008232640088089046e0d3c69385c31ac22172089cd3d0b1626440f4801109ee347c2d085a30ad6298c30d8c6d18f2004410e8041052a044c1a7807f0ef6054a089cd8d041a34f4020831b0dae0cd4188831318be28242f3809902960b1c26282b1022611440378ac282270a646e082a1089627944f4811315c2082c5b342b180de110c1588ac3939625ac167893f0d0e0894115826d0b02223249fc70b0d82180449f4a65859e16047454a5194a22f62531c5c9190e3212528c0f3052d28f62c0822c946b26ec29f887e942f09b41124a159b2a392a508c36d1be50ac6158847e9397272c4924a0581e6009a4fec5e10dc6366a089c20704122bac5748acb1586146c068811293e72ba42158aca93cb27944f4c9e9116127964f28b6904162b8a4f4c8a3119a175c45249e5840e082457649db87c6271a4e9c53f118d06e62698b5882a7009c05581b902a605fa3d4c7b3158a1ea24bec5fb1c751de62548bbb004e03d420c445188a225f43bc49838bf631124bfc7090d7e25fc34a899b13a60f8c513497f9dca296a228c9c714761144540497d88aa114c4d6496b930a25e429e8954929f02246d1493f9cbe1a5451d45d581ba177a0e1c1c30ba924ce48d8b6304122b9a491c7d10e9614fc3e1491b840e082c56e48f38bc211246d3485d859a0b240aa87188ddb0b7466a4485894a33fa13fc07d04fe08ea1ccc627094a1af2071c90101c50c960e284ea81c7385c071429385262fca071c01113ca038a149ccf907322fe2071c1df0886038c0088c251265) (q (ReplayFast.packedGroup 6 0x50a6e7c0270a0a373a751cea3106913ce1ed839e890f13cc24347f98a2607ac68a47d78fae15443fc4d4787f6351a1dec49907791c4e24b849f105d02ce01780b30e252a865508571152125ee4b9857112f524e62f6893881ff03c407f802686c3061c1b04b8b97ae2e2a4dbc5f7136d31a60168c68801f081c0074f1387ae3c4a005c0bf001504460c481109bbb02fc6ee4ed989223b62767c0b91d9d32ae1e88caa9c97160c72540e38a12038a0efc50903bd341e24c8d069c8311d47a942bd857a3902353c3cd0d4d30d61198c348e47129c3914ead815e3ab202ec02900b939f62fb8e7c811b05ec046419782de065a66dc58519b52ec62c18bb09a63014c69849cd8bca27322afc6110abd370e2be8dc29cb3152472c4f5d8c52321a61bc043186d0d8605883609d6f063c75b4c79846e31e21a8c041061e0ee41a84f5b8346036c0bb815a84b7096c2b08d0a820b169473940f5820a03d44674e818c4e3a02623ccf11c1511860808f1e825311840948c4699d7163c6754b8b971600427acc629050a0d5a60acc15158d38fe2f88e3f1bb23d5e12f8e129eab018c03e80ce9ea703fc1a0841a9e1b13d46ec852304be3c3268ec5e51a393d465e181229e9f18ac25284ec882f0cbc20b4f4d88e6309a108c18d042134061688d009e97189c25184e89e930f746444f4788de32222ccca9d154a16645514f45856a3a947464bcf85a601cc24f8bcf04593d0e27b81131e830cec6d94ee38ad6159412d85b284bb3b8c2e4421180d608420dcc1b91721077615682af04ba0772484c1db05920b3412e81a105c9156e1c789090ab504a61fd8d25025210fa5ebc58717ad3cfe2268ac69e7b26b422689a29e77330c64b4f398a8a150c4e34f378c523502002c3cd00093cd60c481b49a9718946a54b3f96122cfa799c04519410e9e1d383c09adf032c637890a98d30de45ab8c691e2d0f561ea8d6e9e63010c01f81829ca703747294cb3897613922daccb30b6a0b22148cd6105213cbe06d815a832f036c0cb815a811b031401ec03d011937fe43f854b13692a0e3138d40936f11b421f486b936e37fc43585490a7a2a0a435cdff151e14246ff886a9e5b008400a81ee979716343138bca92e315c44b845638b062ec42b18ae69c8311f42fa860a823304647204f2b8b3e3732794c6290b1e0a042e44ccb8b46332a793c61b0791348e15a8d229e4b009c0778dc693070ad44c14f2389ea1c7a639c2b306060c1463982aa9e43072c2754a558962295247fc1a311fd1a0602b86809e3f118c692480d85a616044064e6d85a61604039849f1cd92dfe19c8b7e9e3b0cfc20d85dd1b653c6e0ab80f29e33152c44d4ee788923b9a469c8d302f93b9e1f983230936102a3acc75914e103ce00a80f31411381e2c482190ad50be614f82f905c9346e0138bbb06663842672c5870b2a00424a7c595129d06561e781950d5131e6063803f011e319c2558c791a360a2a666c0db1c0d090605e824098cb186c0c24c19817e33924dbcc19136e31944e14ca98b5a16cc1ed856a978b026c0fe44b989a212e24acc44d08a625620ffcca9118d07760ee81fe8d0307546b14241848a194a107c6271dcd003e12083cd06da146c6ef86b50d461a04007400b879a06241b58427178a002c1074bc586d606242138ccc86cb0f341b28bc49b0b06346c2485d87ae2172612c51f18492f7e0c68bde9e2f02dc02d4ccd87860d6a353c3651999199e33386a706bd3c5660081109e2710ac1af4405834a048a070c0570bbe0c4c0708bbb08093c4603180ce97bf0f3c5ef4caf80a632ba787c18b04861aa26b1c3131ac53c361ee85b09e17026c04e85b29bbf03042de83ee9217093c6ef48f18afe15f447848f7924a242c22988f69e13213c29f89189e0f12ac1df4e8f8312109c0884ddd879a134c1b583ee86ab011c1aa4c81815e32026b9c3ab1d1d34fe05d837d07de323402d420f841e0f0c587c00d06b52b0616681a1059106fe0df84e495772b0455d820715712b06104820b161d18166ee8d73040e2b022e0c58312d6168c2e0446f8c42160c2df846f0c0a17cc2d08acf099111be2c18d3f08dd1fbe16782d10fdd34fe26b8d3e9e0b032c781c03b00c93c0623d846f88de12fa69dcd3b06990ede1db8eb29d3f0fec74f4eff894a071422748f38bd623ca77ec3f3089210326a4c6271a9134ae2388d2a99ef0cfc67b4efb894211c46964ef988e2380a6fac463020237d277bc58d0b7d3bd61618d049ae708241058b1a971716545eb4b6b8af635ca335cb6b0a362e2a1b0c161036905461b0866b02a13bce2c885129de3183c2b9849f0dd1206624c849510313bbe307856f1dad3bb614b80431d313bae16984990dd13ba62718ee78c3a16fa641c57f045a320c2864c95992a37da679c0bb19e53b963c587a09dc7334c2df440980661022243c573071e12442434ee189fa159a74cc219043a07ba128ce9904a2170276ec4ff0bbd3afe0f4828892fb25f40134cd387ba334a567c1a31d7d0136025804d00a22b3a61cc5fb18713b6e239841e9cab12940ad4c598952395201ac03518b13b661fb84829d730f7475c4ae789fa2b9a708c4a9083933de1fd8e109763167c67b405d815e01725bfc4a7083d2dee2f2849d0dd12a6654c8b7b0a2e2dfa54cc51b0a322ec245fc8b31532) (ReplayFast.packedGroup 6 0x1ecc3d88b8916ce2ccc215829b048f379c12382f081a314ac04f805700aa014c2f3873309b6383c398872b01a21f0407c8143038a14b2068c5e70a561cac0ae87650142025c3a480f903ea0a3402b805500a62c6c5968b6515b6034401580e90cb6328a26dc4db01a51cce23e846d0f41179e2f3847908da1ecc3cf87330a6e1e72399c5430f3639341f387808bcf1d9429587a30bda01540298e0f0bce12bc02a80530f66361c07c8dc88a571d9429587890f161ccc02987c708860e2a3e3c76b05a217b4050809700ae01545de8c750e2206bc34b87b305d611e41468b6705362cca3e1c055095e1344593478b8a561d2c3b582750f951e2639587d08a571cac3e887650a561cfc2f685b70ed61ccc168876b003601242218479177a1ecc3848711035e361c338869705da0bcc68482d905ae0f3c71b452b8ed614ac16887328a571d845f485e50eca034c02a80530a561e2414a81428f13110c23e87d10e662ef43848ef100ae1f1c3e1859f0a4d1d8623c873e8a571d9406982c30e7e11e4236813d0a5614fc3a5452b8f66028c04f805700aa1e84295874903ea2c945a8842b09822d4a39fc05307151cb62248e93093a2c22395c2c301a5179e0e28c4083a704040a140d381a61dac39f85e70f661d845cd87890f1617ac79f870f0dce074c583872b035e1cb426a4b0780aa014c5838b29826a0a5a0e9c5e7013e025c02a805303a62ca40a34b9b8bce1dec04f809708da31ec0e98b2981f207423b0c77b013e025c02a805308ea074c0a380fb03a1179e06987950ef611e42f3473f81a61dec4f487930c6f11d42f3c10103a5034e4f480d30fa1050635f8d4c81a7034c3d981410ef611e40e9805300aa051c04f81971a85050602980550ef6034c3d98479028e06ac0e980e70ed6015c1548ddb05aa37042248ac70e121c4435f869718763bf2069c76b0ef60154029849508a6034c0d581af18f605045cd80e70c6d034e069845309961dec66b8e171bb6179c6c3872d97d22d6c02a8b2908561cb2069c45309961dec0698cc519ae1d846238c6d0e5b1dac02b805500a62fa43968b2916b62d3c56b82d10e7e31d266bc453092a01542368e0f03a612bc0738d18998b034c3b5877b035606bc5cd8c7b80aa014c236814697370154029872d160f03e40a040d388a6125402a8053158e0fcc38486bf081a039c6f283f3092a114c56387090d7e10343a0803301ce1084265809f012e01540298c47173633cc31d8c57028207440ae8ce101d203440698b0702e22c8a623c7611b0d2eb60c681b4973701540298acd08562bca59bcdef166d18de56386371df927a66f4877b1a0a027c04b805500a611f44f48c46971b12842714b0988921d02561c4a11a552a1610e82cc9183011476847618bd617b43b048b983920c1a299c53311722a142a689b89173150429a89b28a6721f445c85331181074e02981d293630cec77947f98952107a3bbc4751e3910462ea8411186d1b5e1d686fe806f00dc03246a18b7216f45c6451f8a3e1ddc66b89b10aaa22da28fc51f13863b4c464451f998a335c2a3887c86bb075401c8a670ff2019404d8d890bf2145414c80ad01322f947af86d700a63c4c28f8e4f056a385c1cc85df177e2c244b382971e8a0b3406e864d026e0c2474c8d5d181216dc1108b9b173e1a8456189a718f6204c1ae46a18d422eb25cdc37517353a6666d8e9897670db45d94e4f94ce00e40328f130136362428f81d50ff23d7c22185f900a60ad41cc85df17da393a789c1d50072299c3fc8065013636240298f669c9f2eec58c844a961300e453381d516121fe263dc19308563c547894bc997923cba333c667021d207e268881e9633259c27246a186ca1a8435186470d6a33bc6b98b18968f11245264b418e620e624e4ca8914ba28ac4e489f4967b09b413a8920966b178c2f28a2c927317ac49c407987960eb41f58c7b00f12c562c78e1c94f711c4250841e92fb2eec20e4399873225f242ec06910b9299e58a8137027e0a5a529ca5314f62a8c2eb8a66962b2d1c1c14b0b81fe106a584c1271b8d2c162118b348c9b2c347a243af8c5a12b430f435d96120d7405a80bf16090d7632683eb0d6a1adc351867d06ba2c5459e8b0b075e2d025a1c9b70802393a59fc1c5094a05fa595c453112d2c3618a8d6096132c2459f83b116191936324864d0d461aec1ae83eb1686134c5954b479ed207544edc9db19712c565c48b55168e2c5426983609ed71124229889a9ed3014c7b28f670a3e17e40ea82b501b93d9e2fc81d50a4613fc7a24f6583b6314c1644da3857e0c0262ec13b18b92136464884d04e221b23afc9730ebe26026c2c3d10b760fba673c5f9054632e66c682c887770eec6524c9d9c0e0f6c68747e1892e1f820e5c1cb019d27b610c8cb88e271c4c408849913d930061ed8da28e4301a43904bc5884a3ada40fc3cb017e361464e48138962268a3fccbc500c91e6640f849d0936204a0ccc0a5013206940cc8ce7127d1af66008eb681bb177c14b80dd1ac519ce30e86190d79121e5518a6b153a121c50343c58c4e128c2e483c5018e1e622c9c5930ff2078c6de416982d212643394799878a1e641df48ef91de27dc2c0891091df15fc2be88ee9ec70f6c6e847178af21c5a5bfc47516fd3d8619d8cda9ebf03246584f5388da))) (q (ReplayFast.packedGroup 6 0x3824691448d891a1d4a3d1c2db1c9239ba3c8c7910a96150c465473d82421cf23d0c11d136e17747288bf3097a12ec0fd80ab00c6344a3cfc581179d1e764b38f208f3707e45f947958296175c52e47938c1e2a323c8ca910aa222ea3c6c819093a20aa3c5c2eb1b8d1e2641985510fc51e16515855111251e0e20086608f03136c164477f83ce34840ab81d28ef711746a347798c4e128c2764777811212ac0c0477583b6149a3b5c62b1b55071e0e38f4e8ecb26d479c89c48ec316a42d580aa8cdf19bc76c401d99d612a400e4757882230323a9c44d03611d3e15a8c20891314fc4d7416b82d612223a5c74b093e12644c3474b9002125c3ff4749883a0ffc1fe81e70e8f0784013474581362f9a32bc4a90112060c0ab81e703c2195a3a1c1a1182d1046796815a8123031c04840098012104239fc00912f91cf60048b40873300241cc464d8012193239dc00916151cde0048b428e6700246e7472b801230da06ec00901b903fe00480fe8b2700242c940f5801203d2393c0091e890976004825c8e3f002479d470780123c8a376c0091e491b1e0048e528d5300244674661801223b2148c009052119760048cca8cb700246b146598012388232bc0091a3518de0048d148c63002471e4605801231622f7c0091d19179e0048cd28b9f00243ba40ed801203b20e1c0090385054e00481528a5b0024562452b80121c7a26dc0090dd9130e00487788983002447e4467801236f2216c0091ac90fe60048d8087c300246c143c78012329a1b4c00919f50c9e0048cd08617002460d42f180122fda175c00909850b660048bdc8157002405540278012009a14dc0091775091e0048a42845b06bc0af41d38146343a0d8c4b1182906b62f584491a0505063f787f705a62342086cd390b9e3b5a085c0f91a9d040e2a5853110ed03ae30889a681d300245ec40d39332119c4d940d18bbe028e0048cc281430854255808901420c4418a83c6814300243ba8027058e294204fc61117a9025e1998c4880e300240818a04803f189c2df40098012007c16089e9003d015e185832680ab0fcc68e4053857e18ac6d440498b22330200fc01f0e9500ce3148356805f2e7c5ba851d174d007e3bd8009057e007c6ba8922803f007c236844300120afc31b87610f661f4414b80e70f461d945de870902821e5200fc76100120afc31b802f003e01546f18e0e805f002415f805700a62dd41048af6803f1ec4772401d9a82004200dc0730459004e2c4861e8013034c15a877b01a61d94004801d003e178414a81e90026006c19f80d10091006e39e85510f21004e04b80a1050e006c3b5805700aa014c0098e2d0b161ddc3bf808f1c3a1cf43a7858115761ecc30282cf04da00bc0388073092e03ac32d863f00b62b2c5538adb05362f6a00fc00901a6007c051801d81a60b0c3e88013003a07bc0698295001200cc04f878d0a961cf204fc58f013e025c23a804916fe19846a481ab0f66074461385db0bba1ea4074879b13be113460a40e980ae14c42a585290e8900ce07480330e8d03a62a185510e8503464f08a7b17d1028e02984751b61012602a805308ea074a00fc2c30f25002629580f901a6007c0048263012e014c009801d014607bc716858b0092023c63285c881471e240f487bd0a961d2a024c13d0e7d007e3c4876b0012007c3a3826d0ea607a4019c54b0f71007e3b5827104ea1cdc0f485430e850026004872b0eca14ac3e880d300aa014c2f6801f035604f40e287b3092a114c6c38601095e1c2470786bf070a0c6c3a087a2803f03e402a8053028611e423687a30bda110c30087090d7e1ecc24a85b707e61d046a6804914ca353c00f84b10f063b9c0f487a6803f00cc3b586010e0e1b1c3d9815d0036028c04f8053003e30541fc81b101d2197432d86bb0c7e35cc02d84c1073e2c0a024c0330ed6110c30087070d8e1ecc0ae801b00a61f0c60a83f9085a06c407486570cba196c33486bb0c7e05346b9805b15a22bac47f8aec801314ac3b280d30ed6028404b80d107e6042c16180f90e920a343a38449158e136c3848479027a1afc3d98d4d092a102c0198009059e1cdc6a7873a80131dac3d98ac70e221a5c0d687070d8e17bc210815d0036028c04f805500a6012463a82eb03620b5c00489f309822bb2085c0d10a561d940508097051a0574069801b0ed6015c02a805301f204340fa8b2d16ca2b6c58d810b084e00ac0748b670cb611e409e863f0f662d340d8805a821b028404b828d07e617bc0ae80d300361dac024810d0892136c5de8479027a1c2438387110f661afc3638697092a3bf42058033048e07cc1b481ad01760026004805a835b0b640d682f086d300cc02a805315d22b2c08580e911ca0d92004c6390c76315c074800907f212d4354424780ae014c5b28adb169a02dc1e68368821b03e406982c30142025c146815d0036015c02a805309b611e409e810d165a2b6c5a68b1b021600ac05b8658821b110c0508097051a0154029810d04122b2a086c1f303e21ecc0508097051a057400d876b00a60434085829b048e2d5458f8ae9036200ac32c42478f661dac3e48727009210ac12381b107c21dcc3ab8d4f07ce1e121f0c49507e61a4435f840b1a9a00cc18583e10c61136e07c80d30586101c3b5805700aa014c0a181ab038a) (q (ReplayFast.packedGroup 6 0xcc0708765122a1154075874b124e17b476b892b1e7924b60f2829a9257227c2ff85490eca13d474f8032924f24b449383e71255209e254810716d210641ffc3ff01d120164028551104d20164c5849f1009209e3ec849f10e120464f188110922209a4f1c49f0926278a44fcabb113d245627a891495772a9c2a44a8d86fe2bf24f8c46307f6129c04b80ff1e3d152646e854901c239cc53385a71a1523766118033806623744f84a3f8aa221fa46ec033113f153c2aa88ca88ab11544de857511b911562b7857b11b5043624e849b102100ce2a481e9006622642aa899a806715244bb803308aa11244d140338a9200cc2ff8113021a05042aa8a3e821b03842a489771d420c6c2ff8113021a1554546410d9272180438486bf021a12743f6410d821a174e2e9840a821b04343a088430aea227a533c2c9181a0684631483d85a60b4441e40338066299c4cd4aa783d2152254bc2bf0bdd299e2a480331d420c6c2ff811314ce2a364d1872d101129b61c7880c806715240f4854914ce3a842ff8113006607946048a6d179630440ad8a7b814a0b7c48f4a6d88fe301a533c54912ef3a842fb804709ea0794189863089830afc16f84db039213024b0c62906060c140de830a827304d409c8304922f0cd47794389871237623f7c9170a7e28c239dc73b0a7e14dc3f7495b807e010c0c247c78386061239dc73b0f8d219e43385510a7e25da1d3cf41067613e41d34915868a3bca3a9c2db06011cee2b7857b122913a63078a9683f30a6c39d40e181c207e4509895a83f31d4c2fc81f901c20ad44b086190c3a161414b8f0d09d204d427149618ea613d428985f903ca0ad406e4917912a14dc44b489d91da14dc44a8449113923b644b84491141218e440849f0fb9218624d87da90bf21a442f886111da218a467c53f122d22a64b08a650a6e233c4544a65965622b24b0c5510a7e29d42298a3083f307e40708961142715444f9c53f153525860fc80e112b5219e465853710cd256e46585371185231e30788c6904320842a8853f1462125453a4821904214dc4548495112920864568495112d1fbe5dc884a8f8f2a542ba89168f87283c2a885939ed61fba0fcc75303f225843a985930bf2256a2c9c38703f31d4c0f4875301c207e42c285930152029c685897d00461f1a2c9c5f91bfa37640fd85b087470c4c4be41f98ea613d428987c30ea613d428980470bf217fc1a28335074614a423f81f9004e0ad441043a38ea613d41d184031abd0e8e3a984f50a260cd407440e18ea60e8c070859300461e2a070c7530b160e8c50980e1003e38743138c8713e60a1c6ea896119b529463f6853f1071284e3a9858b14260e8a50cc465071527ce3a9858b07463aa471c81e501de28d21d1c75303d20e8a39dc0ff19a90e8e07086270ea6162c64385c907463114250873b050e307427484ed08ba259a17fc2ff09d11ec662285130bba17643d843c58c1e1ba47788c2a87470e8c0f48752874717fc3a9811301c2241475083a3062235821d1c4f50c4e162c4f987b91c360f142cf85a518ce0e8a08ac9cb1911038650c8753022a0382521c21f049e389a51fc7ed05a221ba08ac2b503da079408a8db3066217ba51ac4670c6e144a517c33f13c128a62d08dd093ab29e429f88b089f70cfc23a84fa902f17842298449102e2f3c4ea49df946614fc44c411593be045431b4a198ea603842c58a139b8a2586198897c92b70d746ec4959944e1134509483192b22584224895a90430454157835d0baa051240bc821102d0e9e1e083a7139620c2502c08b18ce2b8a4f9ccad1b650386070890493d339ac11d473b9c7203dc07444fb988a144c2ee84fb0e75277e2ec82ac935f0e9c74183c0930f03bc074403397ca00ca4bec1e50e4d0ab61578c4d0559248e27d80fe920b286451a40e18ea6162c75080e10f87011c27a85f90f86349c4ca48fd813a029c0e840e18ea63a8402383350bf213d447e852903f2009c2ff834508fe0d742ea80e1056a051247ec7070ea51f0e29481f90f8523b630788f287130d741c448e5865e130a449c453112628a2468c5310a9639c4467c45311290066012801903dd224e29f8892889f073422744898912229a3a9c75310eb21d445d853f150d22e61828eab024a0aa243ac5310a96230a244c53f14d9040e72c81031cb2122443a488f8c520c2c45c80aa90030a142e447ff892a126c44247c981323b32291c5a50a451d4e3a787528f8f004473047c38536357a3a9c5490f221d4c3e387c903521f0c2d284c88f871f240d484c90f861e9a3e4c2b50bf2322c15581a7099216943e147c78f2215243a988010f921ffc30087090d7e1f1c37787f70eb212543a0831b10ef299c1c347c383f217e43e185229057070c05583c71ea91ffe31384790ffd200622187a90c4e1ffe3d085a51dd11fde44c854b145d1ea63d487ef0a96241450e47ef911e113444847a9947e11242298f188f43189c23c8f211dd206fc3d447538bf204743d087528fc7079c35447d185c20b8c05547cb90de152c4ba47c98bd61bbe3778a4a8f8f2fcc28087c389fe1c9a07ac4a90bba03d420c47c19e06050a3dece551c6915266ff85550a9222ea3dcc6271ded1ece313858d1d0209743bc47b18e5610723d4c5a701551e9e2d285268ea711b472887310a46) (ReplayFast.packedGroup 6 0x15442a188ba80c310e4030412f878e04bc24a849d080b28ac2a5889684bf11e415f81cd00a6097c50c813a84bf014c0e6835d0a4e3ae4275413b828e142c202412f878e08b4019899d04be04bc030874b0ead01860198479082e0a5c03081e1024e1cda097c0330bee0f1c23c8417027604bc3988cb31cc63aec2944439806611e420b8061025e078439b4417871600ca12fc0e1078e247412f87cb1dad097e1e38aa0845b038421c81fd006610e412f85511c9a0f1c0f488eb082e178411682bf052e039c463862f0d82135477e889889ab220c1f3889a896f1784317870b158e3b5c2f68854845b0f1c01984390f86097c2a88e4d03d223ac20b85e1096e1a4c317860f11561f9c434822d109112de070870b158e2ef442a425f8872038425b81fd948a201412f81e503f912de07083c70bd6283c01984391c9a07a44758417096b267476b4439882e0f1c07080950aa2150c45388b50f0a215c229885a812b105c1e3882f0bda09cc30782f31dae09cc1e380951c450bce1768a6508a6152c51542ed8dca29ba139c3c71512152c4624095878e20bc01980e1121a1fa43c28a6f012a114c5de846d0e1e1e843738439136e12bc26a897b1a260afc6494095878e20bc3f488b714de1e1470283a900660d8c5078a49177a1c2438787110d7e1b9c34b8d4d01ce0254637897a812b1edc3dd8a6f035e135417682f3096e12d416b827301291fa61e3854b0ae223123f2c7e90a6e15443f2478d949a14fc45044959d6a20ca20bc3c70066202c20b87f71c9a150c3c644178fee14dc20b8495093a20b220bca1f0932206a086c10d082d05260e6814890b717b477748378ade221a3f4c7e90a7e20da3d4c0e10f52216a417c0e11286152c42d47cb91da152c3e548158a962a42226c8150a9622b422688a090570f1c459481594de113452447f78fee207424c8a228fef125424e882e8fb7227429f8b4714611f2e5158449149117ae2f585ed126d1ea629f89468dcb152c456450b829203640a34417939e127c40e43c7878e1b941d343c7874e00cc28587a90b4a0f1c28583a70066079c0f0829b0b1e172430d84168f53163c2df861b03ce07843c3c29b082d107e0d0871888330d04021841e882f11d420c8475082e03fa291c2c915820b92285c3a703d221d40708523074e3ca4285858f006626443c3809b013220aa3c3c0e10de2318c0aa8ac1033608cc6c846f185960b240aa8e1f01551bbe4ac84530f0d054606a81508a1700cc28583a70506026404d8f2901c20b94164823300c60e2c067813d16511b960f488748a170e9c0f480e10a1621d4291c5a50f4e31442e143c7878e08bc560450b874e07a41d3850b102a2c52285c5230f520e9c79486f11d461f6c3fb86ef0f961d640d6872d05a206bc37288f91a6a142c52f48159e520f1c4858ac08a470e9c0f48033074e038429188748fc70bac14b452388da1e8429189b70156045c2d387e31cc51e860f08246823f100c08f815901c91d2e08d8acf1c1d19560e482851e2113a67978c0c8907079451a43a7874e23dc2c589ea889f119c6d9413f867631b41c1813f070d0f161fa8482874f00cc3d083a70c4e23dc1ab858b003e1a1c313844f039a18742758f49003d0e9e1d3803311ee13a42218033074e1e8432a8815078919562c684a70ca913a62c58d95188a248c78e441d8e961072244ca3308a629e21d3c3a70f42224a1d3c4890f4200cc43a8a5113aa12641d383c4891313a431487a1006612246d284ad0c523d642c58e1b1eba16fc4428a7b11cd13a63d0888f10160f1652883c505a63c221e2ca0101c21b8c4fe83c513a613a21d3c3a711a300fc502489393aa114c4ef448991a217fc449848891ef1e8443a44899ce21222447c6290066163470d85bf19120f6c43a8885867620c663383c08f4304143d08eff0065205e0388296901f06a40d2843a8fc3140429447a180220412291c5f719690416082848b00661f8469e880f0a461e82407c58d0cab0ce432a83c88fc3041424580330fc2393440586271b491f8608287db9d4612743fb47a1901e152c309c7e1110a12643ed4105806617fc2f0888f0b1639340828ea106360d0c0f28a35122a25dc40b8613181a052c0ac84c90f42294c3fa89570ffa235c536896c8feb0b443fa481781c2223c48a8977127200cc75083430b16079451a81051c9a34f42ff8a01181a05644c984c90f423b5c47b89590b2620c41368816922b223c0198ea106860cc415f81e50bdd1fd616787f4911f223c60685c30822169c0d0891e911f223c070893f0822350a482c043004d2376098838a8a470404291488f81c2237415f8629111d237613e8c511a161e9c431830a913f391c123488f86060c1c629819b0f4e170c2d3888e90c70b7c16445239586385477c8d9d1976176c2ee852290c3183c4a5481990c6127443048058bee37623c6c8190f1a28723d8c3fb1c8226dc3c9c1170cc11bc630786f10f2500ce01989048e9703dc3d843c58bc218041e287088a93125476b4033954e00ca0a0c0c5047500ce44f80330bfe15243b28915028212a40838b6903da03a40ab8a08828300cc44f85ff0a921d9448a88050066227c2a488dd0e9603842ff8765124e03ac22a814112523b5c22181010942380c5b483fe924f1284230474b91ba227c0a085490bfe))))) (q (q (q (ReplayFast.packedGroup 6 0x3d7c6c94447934e204c4d6441d816e06da1f9c5dd0bb6227a09cc44914fd012609c841d138e107402484471475012615f876b083a113423a826300921e6451d883b14ae0a5c07381e907e5111e2238a5687e70fcc20686c30d1215bc503892505a6006a23ac54515251136552841d857e1dac5e1847b17ca107209cc139138e24d454043e387c6280a09cc2bf02722fba224ca5514d104e631282bf185a03bc09a8139060e0b7c0ad8d7a887337b43b18af08837106c4cf8997088a26a220ec2bf039a04ec029441b883638bc2238a40883728345104417857e2fbc14b813714222702202cb1918bd061607d8184836304040d843ff8bee13d457285df080203a21e3ceff0225042e0e2810a806b071425280f919ea00d40bf4247811212ac0f38ae103c2091a12fc5cf04be009a01ac0350ab90ed605d805a81ff03ec1e380fe868b0e3c1da41b1868a06c41ff8738878f0854192c2cd05e72b04797427383fa03a20c2c1c5094a06140418d4f1e9a11cc6e587f884bf055c3a18d42840b08145c142479be214b44a7422d8bfe1d92114c1070cad040e0818532818303046c240f5879e03d2076c0bf01d9001605b800483fb13e448b41df8bc22cd20d8c3fd0e4504a62f98128835b127c406413f8ae6156a097c60f12e102f605e8f0e821b063460c40f5831a12e2076c3cd199d02563fa87fd05a6235a030c83505a225d2019c06103d200cc48082bf052e303453d8f2e806701840f48061012a0f1c01980e101da03d40fe8867059e142c29b8551108d03d604a83c7002203b637c8551107a1f5416787d680c317fc1e388bf01da0184070825f0065018607080ed078e043448e8095006617fc45f875f059e0b4424a84a501f211e40e2817f029601840978d5702860d7407a8405089206b430086d50e121afc09f81df1dce353c114413f921e353c4e440f5984e03d42ed852880c30f1c08680950bfe1d7c168849501da071425288bf01c20184533895b15fd043609f80ed00660f1c07085ff117e043412f85ff117e038407c8b3f038a33d40aa823318c60b22086c5430aa203842ff83c7117e03b404a8033108a0b3c086413f8aa2150c0768095078e00cc07085ff117e1e24168810d84be2192076c3c701da20bc20d80ed878e17fc45f841701da152c1e388ca81db105c1e38a6f012a185401980e1027e20cc07c801103ce078408680ed05e604bc3ca82cd186a05f40d581b114b904fe30a80e105a60b44487897303ce308c15f82f3080a0a5c3f18bbd01ce03bc2f587090cc21afc77e812e821b0a6c6cd40ed8bee03b41238edc812b038404a85370aa204fc42c80e1027e10e44308033083a0f1c04a85370aa209cc1168e4d021a0c94429885111e6215221cc41d012a14dc2a88273027e038442c81e90022043220ec273051e00ca20dc5510a86038442b413f827e09ce20b8094827f02542a888c7083a00cc1398cf90c3a33dc19f8e4d012a14dc2a8822d027e07b431781e50536106c22186130aa2038425b441d883a02542a888c6883b00cc1398e4d012a154409f841d0ffe224424b8880883b03840198273012a14dc2a8822d027e17b42f086e90e120794300859305db20145128a4484e700cc139828f89f611d4080861d1a5909ce04a8551078e00cc29b822d027e22f430785ed087108b62b788bd1c9a20da09fc033027e03de19f8efb1b4203dc1fe80e8827f02542a885370066038409f88c303fb12940e280f902fe33d44ad84791c9a07f40f4808f1aae397a09fc0950aa214dc08688c2812b0f1c04a882f078e04fc04a87a9051e04fc20e822c812b113404a813f078e00cc139860f15420bb42f684b501f630a45bf812f175e08a225ac2ed05e61524202444d812a04fc1474439904222a476b40958bda04fc1e380330bc210e425a809502022dfc4ce88111c0a1ba438486010f62113225ac82b087304fc20e822d0bc210e426a860f078e1f9409f84b509321ba438485ed11521802192c5f71e1a0c9209fc13f124e04fc1e385ff0d26071425285e9117e17dc030895b03de32dc3f045e9878e04fc07081fd0bd11a4e08683c70bd327cc465413f827e0f1c40a88ca827f03841e3891d006611e421c869301f20714252882702fe33d44ad8d571d9204fc72681e9011d04fe01983c70f1a1fbc26a860f11e604fc2f44693878e178421c841d021a1f6c3f287ef09aa180424e860f18e118be0838e1103da24b2147c1e9002108de11b828e8bd7009412345e9911214fc4fd450b919e212a25ac8ad0a7e29d220ec3c700660cfc0f281ed0536368420e80e10836117c2f58443087212d476b860f09a9107624587130b22107220dc33f0836304c27c80fe89ab0f1c462853f152912d6019833f03da079414d8da108720f1c27a8e4d18261c4c22184b488730f1c019843903d21cea21cce4d03d223aa114c8890a9627d2097c8a10a962922086c3c7006603842f0822d025e07a472688eb04be07f40868551118e206430b868b10be10e43ee8881108201cc2f4822916d510e62f086170d1627343ef8843110609c45b58073045104360708033078e08b409781fd04be07a4726891d133a043447585e10c2e3b5c34b868b11d623b426a8449103a25744e7843911e91356475882312ca275c47d843980e61dcc13682299aaa08a2097c12f082f) (q (ReplayFast.packedGroup 6 0xc165678f5b1a850bee685852281fb03f4490857712210bce1968587056109f60548e56844f089c13e8a8e85d728e47198a36827304e453c42d985a21fca0dfcacf037d0a161bd837506da2eaa13ec5770afa280a13cc279145a0c7419089f684f30c7c19089d084c72ed420b422d85a60b3c3fd42278af215dc4fb41d982b6350a0e4c7610a4d071e0c98b4a837b0e7466e419987b215a20a4c2df059504e653084b1149d03f62bd857f151d029e371860080932a0453584b114ad006e024801b0c5604e200dc2bf0092006c6588297024e04dc04e80990ed1024623481c68093240404882bf0ed602440e68049050a09f4048862b057e006c1828469028e32cc671404981220afc3b580a7045e012404882bf003611a40a3819f0599029e04882bf0ed6024415f801b014e11a40a440a781220afc00d8043014e094c17d828b01fa0b6423480ef028e380421b841a81fb2bfc796862b08d213ec16640a780a6024600d86d10122029c0f0801b1d52089c2cb86ec814f006c04882270122006c7548707196e260a048c091057e006c07e862903320c1c18180a70b1a18a470485c483330afc14b8c2301fa02440778281050a010c63382730b1a18a457f83930b7e0f041ed878081fb0afc75282bf052e024407e80ef04e503f661181bd012203f40cc8353151a1d920ccc201057e06644998a110891066600c85950bb209e4117855b003208bc1798d7a81fb0afc61181bd01de0804048801b1e6603f4175819912662a34224419998ce3b1c1e08e450882161c0cc40fd9e6610042e3843f10620c1c30d80fc837b006c2fb82bf052e010c0de81d91c8d06f636380ef0cc103f65fd841b0cb6177c3958595062e0efa048c0910036089c00d80911d5238e42cb898301de0754013409180361b4415f829701fa08b40488c23057e010c077826303d23b1c22081c908ea347c50881bc8393098c66d81c884c70d34226422d857e0a5c00d822d09ea010c0f28496845b006c61180fd04c6024415f8c511cfa12d43f1822c896b0d3425c40fd857e0a5c07e82bf040224cc508887e81fb006c07780fd0bee1aa47238496887f04d4092843e874f03a4622861d16d1024600d86d10c520afc00d84e9050202442fd8c7305f617ec74b82270e0e12da048c4e90c520244611827d050212b46a0891e814f0a5c09281350875024615f84e90a2e029c14b8043096a03bc048850b1e5e028c6bd4091857e13a414282810a2e029c14b8c23096a314c17d809104c60f7c32e85a50a3204ac60380eb074e15bc4c645199422157422a83a7131a201c49788df137201cc0fa8ab8896b0afc2748517014e0a5c0218c2301de11d425a82811d32302a28bc4e9050a0afc26d89608a17029c1ee8f2f1afa35ea274c2bf0c520c1c181819b0036130414b8135024a18a421d873107ba392c71584e8845b03ac11689b3100e263446f85e30f3d13ee27684e5097a395226bc2d300e628f226ac5830b91125e5728783004d1136546822d082d1126116887c8037240400d4417938626341f389aa86df044c1a6401b9846006a16ec59f0eea2b9a09dc13b15b9072654681bd8066125a0a8cac91afd037606e85190a362e8a06ecb710a2e2de200dc01b089a037209cc2bf0891037600d8417057e1124658862b0f9211fc225852d176604e42a9854f1199006e06e8c6f01de03f400d858302a207240de8f290cba06662858aff014609cc4a4415181ba18a415f8305003605442d084c082a3160c2df413b86de2dc206ec13b00360afc0e481cd037a0a5c02180ef024a04d405182c5089613540f28cdb01ba11d42998d1f043602ac2d48d890bfa0b6c154413b85ba04ec131801b057e0a5c02180ef014613540f281e90b0a336c13980e901ba11d464c8d1f0436152414584fb0a2a151429080990332332423f805319fe0b1c26b855d08aa2b4c57a8af9159a0544579455d81d61f64439883f0aba21c22b7c8df100e26642aec5e50f3d04ee15f87530275135600d82bf052e3bb443184b485bb0afc6da8d4b05ba135400d8297008603bc05185491dda0b7c25a455b9952159a2a4c1e90b0a336c1458475013a3b8a2a2c2971ac22f24737453399b6161427b8c991be634ec1ed8daf17e2301c296c4471749142e051856689ab0b043128306820b08cc166401b80360414226c2bf0c521122082cc6f057e006c3148f29020a0c0c13e891e820b006c15f844d039204d40de8cf1008618a417d810506ae040a082cf2905f618a41ab8cb712660414466445584122dc45a78b2f16ee10ac002444d803618a415f8305089a0684797444d80360afc6c78c0c8837010c5fd85df0e5613e40f7404985f60b2200dc01b057e01245f2876a8093006c20b8049083611fc20b8be5196200cc04d809d153e16c43504417857e113200dc0490036301c4e0401b857e110c02484d50636011c20b839303ca13ec40189bd133e265c43c88db08aa12742f7874104de0b4c0fe86c313121a2400d44fb857e28421c9c39306a5105e26a81e9069a105c65e847e882f012420b44d58092270425cc2bf087112de15f8e391d5604ac157430198a2314c181413b857e1dac6d1847f027501260198048833304ec0cc8300896b3cbc16644979bf2270a24ac22f13b906660a381991c1511d632c830f03ca0d4a226c6250893) (ReplayFast.packedGroup 6 0x166c1b28b6f07421ad41f583a91ba10e863a1870a836f2b745a780670e86043431c8eac8183019c0288743048a16ec06085530d6a2d3c31e80c9036d02065b8805116ee1d0c06380c516c62d3c0408b7300da0e845bc82450b76154a1d0cb73018a2d3c0638b6301862b740288b77079e1d0c05683ab16de0e841d483eb103e1acc121823f0d562db45b08c7f0e410eae1e7802d0756246c5fe43a196e601b40628b4f031a031c5b180c315ba01443a185b516c208fc31a83a10aa516d602080c716c6030c3a1823303ae36dc57f801d126616f443d8331102d0e8628a85b71e1502060638b63079e1d0c0408dde8613001c78b4081818a2d3c0618add0e8602b435a86a30006031c5b180c315ba0274122823f16f22d842b0808107420c2438085150b6902060638b63047e2d841228b790102096a3a4c16116891c861638b448417082c02e400380961ad4358863d021a000c02d419595ba00a40258b6300ce0f3c3a180ad075a01e41f582230d622d843908195168a0b1c5b647478e762c723a1c36d16e11d06580813716391cee0ae81611e5e2d1239ccc810e670884111825b16c106de7568adc81731ac433b80b909a606dc13a8b9685830b046da472b8af62dac6aa8bd08e4b12a408387488e473d0c2a28cda8e27055c0828ae08e23084c11d45938b263434130877e89c70074573430597262e3c2118b90839b189c2718711039a30fc00d8305185907363888713039a271a388c71107151c4e1b184e51ebe301a0e6c62709c618742e48e01039a006c485864f81c219820e6ce011d02189c5c681cd19b2242c0f481e70706193c7b1871f00651c4662e84e48e1718f4756424980d6092237ccc8f11a516e62dc83ec8cc719ec33186ed9d6e108425f453399b62bfa159c2b31c2e14ca373c62317811b961618e788dab04ac14b4607858630822e1c5f10c0d0826577820916d9168e27487708ac702dc02f44b98b1618847a343e180a201b41e9865287830364189872a86df1864793424f803a075c313824f1a823b0c28b84b8849f18740eb8e1d003e290c23c81c11216032c1c541c18b420c2c0e08149034613920bec5630bf20b7200ec1d7003a03cc2c6856515fe3d0427b8a4281e703cc57f8039008e0e1c00e40f38b16264400e801119b6075c2618011003a162c0eb8cdb08ce0cc4163824f0b4203cc30d85c9046e0f84038817c81e7336c0798466849f16fc30d80f2803b007425286271b4a2bfc0e2895a838705547988afe803b0074619858d03ae290c2b28f4315fd00760eb8a43003a168c12785c2803b075c521801d0c3630cc0898aff12b618a460e85c30b42070a00ecc33002200741b78cdb07822ec408143c18b0615842df413f89e216e409f403f867613dc7a08e4d0b223b8c64c809d038e0f0401f8b208d8f03ec0e28cf48d8703ec76d436587622f8c1b246a18be6182a1ebcbe50662075c2748d6e82c7197c34f842b07ae2c3c0b14693814a02641464305860a13940cb834a815302a464d468d86fe0db457d46898c462f32330c2c904a6148a32cc0cd0519195e25187f089ab189c26a462b96e20f5c5bb4121852e010c0f281210a5513e64c681eb900e237c136879e8243177427c812083c7078c0f58026824317ec0908026828305044f44615927e272c26446138b0a1212302c2b10e6517f63088a5e83bb25a40ee45eb919a14d454e453385b614cc2fc87a28b9711f400d440f8b96103a1f1cd1702a50c8e503832314750c661fe831884c7098c53e83e3138517a63b0868c8643160c19045d3842a0b222e7cb0d17610c66199839d063111c6472860483bb11c44f080fb185207722e3c2dd020516c62c38ea70af20ac62c383330561159625580851c610cf62558085067906164b48184863f0c7c2b245a9873a009a0e3c58707363c1a068c29b01a106460c881c7164506460c78191167109fe13f84da8af315e42e7459785aa34322c9c2190a4515e610e82c88abb08646868c9d1ab6136a2a1c5090a86152c2ae41cf857e3bb20e0c1c1039d15762ae8032873f0864690839f1582008c0ad456f871a08342b5440f8646103a2afc0731b75157646582dd10e909662c180a504b20c820dec5030379025e1fe809685ff18ac17f416985a205a20b5c49302d5154e05f8bde873f381c64e839e8a930afc3b541cb80c6072a26ac5c309aa37520eec1c5080a33d2090c12103b901e605a80788a8b13dc2c2856b145237ca293c6bf0a4d14ce6a88e6f1b1a14ca145c79d051514ce0cf82a889870d0c19885ce825b12a4261829b025a009a296c21d02a507360e684ea839f073c32e45278ba61ba2290c5830b3e007a226c44d10991466157812b1b8d145e2c58e1c86ab0c4c1aa450b88c634ba1dec2d10779113659e8981167a113227dc32d070913a607789048973302410f8410896f041c3a48341065e1d1a25aca770a7629f211bc03f046d11d673489fe889f0e3c6e1444d84de2352224c26d1ccd11062c7827b0b8910fe0f2841b8c6e113a20bc33f1cf50f6e14d8cd4877f336c019439384320c9213cc97f138d034e13c80d286f7178c3924375871e157a1a6c5670ad2140c1cf43218cba159a183c8f1060d0c7e1ee8ee2863b167c18bc4fd1cc50c1e4fc858112250b663088a6a845b08b446a822d05b1087e052821f1581))) (q (ReplayFast.packedGroup 6 0x23607c8c6680b72b7401586a30c7a3ab402d805f1622001c49987010472037412a8c7881032b74025802d06c623fc0d18b73010218f4756805f162224cc0ba8c6681030f3401586b507c208f405583dd16f20204124824507520eb45b08b6304622c42032c137070e00b202ec6bd0d4d00de05f84d102c619dc79a402d806e023402e802c80af00ac1d4803d07622c42016c03702562cbc5b88037026e2b740328b6f005a02dc02d863900ae058c06040bd847a09ac1468b6280af00dc0328b6f020211fc09a8137169e2b7405e85b700ba00b405b805b0c861aec02b865116ed02f60328b6f006e040409b8add005a04d45a780b702562cbc23f842108862854073805d00b618e431d865f0d360444381800d01ae147c284832906560ea420686c50e1e2ef4131405d806e019405e8b6e806f040401b845116e900de01b84bf00ca2dbc210822300b900de2ff802b16ee082c0c5803715b9062e5bb8b75099a2dd45bb842100ca2dbc0168379047e2d3c22d81250d922cbc32f818a847f133c3678f1684172dd40328b6f04162b741bc8446841701945b78127165e10941b989a280cb082c0328b7516e20dac4d18427165e04945a784d31359082e0808065026a2d3c0958b2f026e2b7423f8b71000a10ac060cf0116ed02e62c58e7508de18841ee85c3191101965b8842100ca04dc56e81350256082c5a7408d826a2d3a032c42116e22dd40328add011a0ea4651866501722d3c015823f018102e61e6837101da1ad4351863d06120d6a046cb7106e20404015834f061e2dcc05c8df716221a940468ca502ea19f45a7815d168a061c12b4065808a00ac032423f82de006c7124223805600da0cac12715b9062e75b8167832e2d12063cead0c861aec0638423084e2ddc5978125169e03b41d68e6516e5031e65180b90d9a2dcc22c84cd1cca2dda060cb45024a3adc59740bd86ee04dc56e40b986e23254756407b82622d3a03cc3d1079e2de42f38b7680bb2b7467986390d3e1a9c5b84057847e2dc202ac4d3193e3c5a015c02b00770f345b8402b80ae2c4401d8b7500aa2b740628b4f09a6031c5b1802b0b7a34fa015c07b084201e45b78057162203145a7805515ba01740158b1d16e200145978437086a0f0204ec04b031602f405c407b92ce017203cc05701822c4202bc079013a017404d8057169e0fe45b1805515ba00ec5ba87431d5a3204321822104461aec5b0871b1a162de42b0807b01870f2c5b94079875201e402e405780aa2b74014805d0e863c5c31d864701862dbc0b380568187015456e80290e863c5c31d864701320ec456c8b010e8d01565b880c3162200ec5ba805d00aa2dbc0b383cd01922d3c0618b1100762dd43a180ed0d6a1acc351864716022c740ca800706b60996213825b824e2cba0cac0c31622032402b8b4e80ab03245a780c316220ec407686b50d461a746eb8409165e049c58e403b80ba2dc40ca8b1100aa00ec5b783b101922d3c0658b630e8609945bc825b1955099602883cd076209945b68743015a38244b384cb08420fac5f086a684cb03245a780cb16c6019c05e86450e8100ee0ca8b1100ba059c02a819516222dc402e809d013200ec0648b4f079a1d0c05687c909960fac12dc6b30c8e1d0201dc381007610c421785df0a1e328422e84c480ab06545b8805d013a026402a8b4f09ba131203cc3ad16e60ec47598b6e80ab2c4456e83cd08861d0c0568ab3074208fc32486b500aa2dbc03c83eb02cf0ea41d681659d662dca02bc0ad01322c043a3807680ab3ab431d869b0c721a7c01483cd0762338467786a716020fb402b816502ce15ec02a41958e86030c0638add16c63b3c02e8b7101862b740628b4f047e031c5b183cd0e8602b404e86410c8618cc35d819507de132c499827719da2db211fc4210866082e0028b2e836f10846fb4195818e08fa060c0c30636031c3a18387126621fa040c3d10b7101e626587c880bb01e402e8b7080f71d0c056820b0b7a35a202ec099013602745bb84d1169e0da4588805d16e606dc02e8b730132026c04e84d1169e0da458880c915ba03345b183cf00f608841118b6104b6342c5bc8557048a16ec386859d0d7101ee04c809b013a13445a783691622032456e80cd16c61d0c37f86490c7a082a02ec4d1169e03345b18099013602741b48b1101922b741e78743061a0eb402e86d70c92191435186991bee12c41ca405d875a1d0c056809b0442088c5b08d0b0aae0e5c35686990c7a1ac402e826f07d901e65bb83cf0e862dc40408b1100f62d3c06480cd15ba2d8c01480c116e60eb40ca807904ca2ff2060c0c915ba03345b180c1079e1d0c05683d507d61acc32387330dfd0f5604e81b787520ec40db43ab824a2cba03dc06700a20f3c3a180ad031a01ec2a9865307422b74065823f8b7a2d8a03dc0c1079e0eac56e80cb16c6090c11f8b6d16c216d435986ab0c8e01ec5b9830d075a0f54390407b815a026c2b086351a160884163874900f518d61d483b118020c3c5b745b58e86377a1d5c3cf0e8602b404e83a10d6a0fac1d483ad07622dcc0dbcdd116dd03061e78743015a2de40608b6301962b740db836596e60eb41d583ea836f2de40608b6301962b740668b4f00a21d0c0db83650ca20eae1d086b486cb03045b180cb15ba0f3c3a180ad013a) (q (ReplayFast.packedGroup 6 0x421d84bd199a01745a2400b8056000c01e8b11000f00c45ba800516de0d9c001800109960f3402b80b500520fac56e86b5024e1a8c6eb8b2e800b00c45ba80030002132c01580070776128c5888b71001600145b983b71ec62ddc272862b16f202d42118197024a2d140c88b2f10ba035400686670d62166c1f7400b96e200c41b58b74800b000c015800707762c44000803116ea132c1e9830d000a2b740938b2f0262109c5a7835b031202c401686a507860584332867d168a3a3c5d08f2f05ae06845b6400587a6000c015800707762c4475686430d760012003cb7100622dd4001802b079a0dac00586b50d6218f40038b73006e2c447568add024e04c45978b4f084e06240064037877200f2005cb71007601140188b7506d60f3400084cb00162b7405d83eb07520e2c1a7400b96e200c45ba836b079a0004265812702622cbc63b8b4f09da109c0058189017e3774313823d001a19dc5d0826b006d01160188b7506d60f34001802b061e2dcc00386b5000a2b747818131065a2d3c652804501d9001600084cb0176001402283ea800f00c45ba836b0006000426586a30c7a37dc211842704ca2ddc5978add024a3ab45a78007162100ee5b8803116ea0dac1e680030002132c015804b00460c3c04b8b73194a2c4405a83ad00760fac56e86b500aa1a8c0db404b880e2dc40188b7506d6014402a8add0176012c05d803116ea0dac1e68001099600141f58b110752031a02ac40716e200c45ba836b079a000426582651346116419c86c90d3e37dc1af8b731ec60372028c40716e200c45ba836b079a0004265842108b21b24365869f0d6a37dc5b980511cb61392028c3d91cca374c1d48b11016a0faa01dc03116ea0df475686430d7618fc33e80af0006000426583eb079e0f441e58b7716f22dcc70c8739168a2d8c1b08079169d0016001802b007a00c45ba8001099602ec1be80048063000409b8add09962dc4018813b079a02ec0148b6f082600ec1d483eb0097016c35a403b80522dbc05d80030002132c0158ca5069e2c441878364806311e4000402980060004265805719e6323438240038002132c0ae8003162205ec0ba8b4f168a061c0188b6f017e06d433d863d19e600a456e403180062c440bd8b4f02ea2d140c3806902ba000426580bf036a19ec33f863d0d762dc402883cd0dbe00a456e813b0ac600141f78269046e2d8a014cb71079a000c588817b169e0004265815d017e04dc5ba836b006100161d483b901860faa001c00102ba132c0018b6f000a2b7401d8b4f027602bc75680290c7e2ddc33e8bac807700140ae816f168a0eac01d8add0c7204ec756403b8cd20532002c07b0002001409b8b7502ba132c5b8836b079a00c612d802d83123cd4213800d0ced001605881c5169d000e00180af016201ec56e400380062dd409b815d19c22b72001c005165e05745b88367076200c40018194800b012c0ae80050c962b62002c15d0002132c332867d1d6e3cd45a2816f169d000e75680af19bd00060028b75005a000426988dd169d00060018125165e00ec0028b750002012e2138b708003000c5b88001031e059a022c3ad162100060028b75005a0d8c000800d0c7201141da8adc808b04c4001c00516ea00b41b18b4f017e000c0938b71165e109c1e6800b031208f400686770d622e846ee8ddf05ce16dc01bcdeb16c5003634f865f06b600340874003969e000c5bb804516de00145ba802d06c62b7407c8007162200a40a381a70e75001e05f802b18aa00f41d483b916e601b41e583eb0d6a1acc31e86ab1e2e017c003839718ce08cc2ac8b63064e02745b64029817e00a4756863b0c8e01dc6b883a902c9000e0028b750006057401b8b2f024e2b7402a8b4f0096108c5b84055806e0eaa025cb570cfa328c5b84037800a2dd4016803700962b7201bc00302ba00b41b18b71006e01ea001c00516ea00b40018b4f024a2cbc032804b86c62dc405d81930002058c7064003800a00b40018b75165e109426684af06c62dc421d816311361b2422d86b10aa21942001c18d017e0f3c0028b75099a01145b7802d06c600ac0938add0096000c32883eb0b6e0ea46528b1100ce00a475680550c720b9c05e810c8007063405f86b50d6e000c31e867d1d5a017c20e8b1104ce0232022c00516ea00b41b1805916ee13341e78075169e0114597812715ba33cc634864302ba1aec02b8704808b0f3c266842501ea02fc36e868f0d6e19fc1f580451e6901d60b3805916ee00145ba8125165e2f14332863f19e601960988adc80b301645a7813100b22d3c0928b2f15ba33cc31c865f032e1bb45a24059863600140168059165e049c1c2405980ca01645a280db1c310166040800516ea134c1b08b11017e2e840328057005a016456e836300ea1ad41f583d116f22fd404f4075800a01d45ba409f96da0ba4046cc6716c502060028b750cf601d63518dd716e101960c4800516ea057412b86790c8e2b6458881750cc62d1202cc109000a06ac02c8146800b00145b8404582ba015a002c135169e04ac5978189026e2b7402580bf005a11b41b18101142a2ac41e68005085610a45bb8065008a02045a2806900b619243368653016e2d8c0468b110052058403a8077076606cc0a78d71059e027a05bc02b0482090c5bc832716d9) (ReplayFast.packedGroup 6 0x4e616781390449007e019811e801f1db408f801f0f7e051c3a68009001e052608f80690f561ed42eb87a4801f047c29f87c509ea15543be8e6308da1e3c2d3800f1c25051e08f874d0aa21f3209dc00909ee015c7a084ac82530b6c6a8849505720c0a08fc7d30276047c034806d00ce1eac39a876d09260b44094879719fa1b6c33a816d01ce30b2094c7d3028e1ed4311813b0e6a047c3b682d10f5601a40368067094204a43d283f702d606ac6d6414782761cd408f814705a21db20a3c7d3023e01a403680670f561db40d7816b07ea181c3cb41418bc638a209dcc330fa504e6136874c824f01c40c1412583d21efa090cc9d0b12086413f411f80ba1f4a06cc6d5055902e60708a9d1aa6038454e80b90bea078476f82b713b60abc095860a817302e40708a9d1dbe010c2fa81ef15fe316c6078e5d18662efa05cc0e1153a3b7c2fa82b7056607a40f280b90512276c15782ab034a0364093812b0cb63d4415e8151097e04e40658b86823708642c48d0d1a42107c2b441118956161c78383c9010a16a2087c0e10a8503fe28d8b9e81e31dec6ce80ed066e03c40f140ed81ca07844f840e58202118c07680e5023610ea076cd2f1b3a018c60180e5034e06743e040e580c634bc6308c290e9e076204cc0991206056c165406387f639ec1fd8e4118960cbc076858901fe018c0728e0f1cca117c1fd8d9f0e620c7a072c117004d018e625832f01da118407f84150c3616241fd8e4108be009c08b810f0286018c07285bf0876068c32e410f865e0fec7208c4b01da118407f8027022e12846118c2908be23f46e882190b12325c1a681410bce10f207fc5890a0a085c08640ed821e0cbc19f83fb1c8230a422f8c4b05960b240a5819f03ae08d411780ff0222367c0fc8787023e03b430d85f30066383c25786830b8a1664243411181e6009a087c10108be203c614874f1b3a043c707819f1846350a087c4c5184609f2086c56709e615aa084c86d0fd606bc45740f58ba60042007c5fb0712003c058846681e7075c5ff8c0e81db008400a85070c61035e2a4805304a60a2a06ac509030a038a065c87f138a09bc2e640c79dda1252061c2c11d7d03066dc8a72817f055c05185870592107c2b340bd80be27aa05dc603142102e63838120816f12441e2400f802a003a05ac4a9096d0236167808c816314043cd40af891e2fe204fc4a90d8502762f28526812f098422040359c2e00d2046c57b1a21022e0f6843e8103171c28f407b8fa2343203cc5731b2d01de736856f035901d61988dc480cb09ec388405f803a1c8a01ec2010079017631285cb1acd016e161871480b313c41bd405789ee365202ac33f077d012e19f8cda803f0acc2a14009801211cc02b847b003e11a402a858b00961764289805b0066258c1508ec50636110c08981e9045a3b0402c405b80aa006a025c58b0096015c004847300aa349c2ef404b80aa006c2c584f5003e189c0f485c90c3e1a1c10740098012012a02ac00900aa13aa02ccd39147500260f4800900b2185428b405980b200244b383270c4e01546354009803e002425d858b0c4e3222004c5f71d4213d425e80570b16189c17885c90196286402d8d9d188a002202dc04709ea268424b40598c4e162c2df405780aa3d2c02b82c30171015e1e380551e96007c2c586270526319c2e440558c4e162c02a8c870b92138426e81e905fe307202ac58b0c4e0974025c58b0c4e07342df401f8c4e195c00f403b90fa03ac4c688df100e254c039826d155607aa00fc517007613dc2c585131ec6007a01dc4f70b1625ac0258627176215ac68f85a10a26362c11b822f07ae03cc023805501560c2c0668d410942093c2648d27182233a43de82cb1a860a946a9829f1422038454e887d08aa00ea02ac58b09ee144c023856b045e25ac04c82870292006c0ac843e80a30814577404b8096162c00d801f0a2e11940e0404b89ee14ac2c589910c4e0e7c2898545049e012c16589031ada1722025c01b0b16189c30f899109ee0e7c25085131822056c49f85c880772b5c5698abd15e6058401d4045930a2a040d7883a807b07d4000403b904a0d6440340398bea3b2a01bc0a304b100c64858660805b020c11d402b84020002005cd791e7d001e0058331000e03a2005c46d0705001e77a835d100a001c19d850f0a2200ac018802d070200e4007811700c6383c759831f0b5a2a642d6803306ba07a41448c5f001500b654e8033022e383c759831e801f008439e400b8b32002c016866b075a132c58b800f162500c601c8029857e00a2016c02d00160f9c1d6894d1cee2322015c023004200e454b800707020cec20180230042045c0318c391c1e38ec01585a30346399432e8d1e8057045c2888403004200ac14a80e503d2068c52182f10c4e100c08b80e503460b2413e84c4805b12d44574007800e00ae01c8029804600842f7400d89d20a5a005c88b0a76280a003c46d19b60d744028ef5022e1cc46d981e90b5a0afc1448033153a11342cc866a800b0054690808a8003000414b400397ca0d5a000cb71000a00c400180010056002c0038b1118aa00345978127024a1de40f48689070a147a006c003000200c45ba800516de0d9c213800d13460e1402e8b450262036c70c84ea801b00c45ba84270212001c588800516de)))) (q (q (ReplayFast.packedGroup 6 0x1bc207fc3e5005501562a78055005503ae0808b7e81bb162c7a08e4d067607f427b88d106de26ba014c629005103466868219019b240c09289e880d7008410e8bff1509018614c854312ea018428a887480c30a642a18033019a20d4030879109fa0a64573859f0f7229c403581af091a292c0ed852480c300cc06680611e561e42030c2990a8620d44fc849f00c200cc06685e112260c1c068868b0bfa185a068c07309ae08ac138820d15ce2a42066c2990a862a1a036c1f500d9032e147800c8187076c7704083819a0742025c157120609f421686f8805700ac068804b0c460b0c23d86090be226ea025c01b12aa037406885f115aa020c02589ad01ba03442f889c501861b940f38ca107ce37c44c740c390fe020c4da89c504ea178c02580d101d6238416786e5142a1caa041c04b05ce0344075800f0dca07a44e28a151336238406585e5059e1caa025c9ad05ce037406880eb1012020c4da800f03d2030c4e288e10196012c1618ab4810706bc041849910fe03442f880eb01fe040e3d78697028103fe56a89c481bb00ac4dd408385a2020a015c515001a21fc49881f5001a00ac06840838036255203ec07d010634343e88d21193a055c05140d1938e00cc0688dff138d036607d87c681a3271c51f89c5009b07a4006801b05ba013205dc611141502e630884930dd1016e554813d1559013605d800d001e02e4089805b00120b3c02640bb918614f443f40b990de14fc4bc405b8a7e155446c404d8dc609b429f89bb14f220e422b8e66801f354c71f800f1cea0f7425c800f80ba354c31080b90b1607a471f811500b611dc3108cbf1c7e3a242c580b917ca09440f4893f1ad616dc27b85c119b630740688d271822177c09182c301b202ec026887f000211541258af9001e2b5a06cc68d041221fa068c1fd05863a2c07440b98b1618842e440b18916285469b87988073003415a803880d31844046403b97960d5437a400f801e154a01cc03910ee17e46ec4039868617e427a80b10a2228d42ea8296801b01a400680391c2e0ad405c801b052e03bc070851f03d209cc1448093007501a603482b5052e03bc3a7800d0072385c05c887f01d6006c070810312a626640f482730bca13e2034c00d0072385c15a80b910fe03ac00d85f9052e1d3c02180ef01c21aa44a989990bca03440f5898d04e601a2068c0b91c2e0384403874f1332127400d895305a20ad414b80ef00861aa407380eb03d21e2c4da85cf134a26fc1fa857111d234744c687b301a2112a034ccb70a5100360348d53056a037407f81d501b2385c14b874f0c9a010c0778bb1001a0a44340839917923a8423f8cb70b1e35ec70e4069817221fc06e80ff03aa03644e28069189e181c2a38619136a1c9c6e28995066a349a07fc2b50a3101a615a80d903f6037470b8297008603bc34081191cc201a40f4851e81b3037415a80d881bb339c15a82970bf217d42fd82b5017221fc00d8137020224cc23f80dd051207a443540dd8bf217d4004810281730ad405c843901720a5c09b8284817302e40238dc7020232842fa85f9020502e605c811d056a04244be8337062617d41538001052e04ac07080dd153a112c07f41098bf20e8a06ec0e1029a2a7205cc1510bf20ad40a780b913b60aa205cc1510bea17e415a80b9052e385c00d82a301ba05646588f051ebe04dc78584d501c215040848b5e82b30ad4508414f804a053a0a8c2b5055e0c4c0ea8726829f008400b82b5184203a41a9414d8a72150408180091195003627f800c81af035c00d41498802390a0a3c27d19d904ee08f830282731c742854125920600c201fc39d007d047e06382c8805304ec6d24015802a00a2068c32503ae125a046c06b14d6023415d896d00d629ac04685f5056e351417380d1120e07a408f408d914a24ec0358a6b024a269c1618eb10119027623e82c480d701ac2f680e1127501ae4528139028e29a40198125134e07a4483806b14b6015c27b8cdb143628547a0831b0a8a114c4f3801d0c021604414870905a602720a3c551114901ae452806b114a002409cc54b14bd04960928a6b0aaa2292092c1250be22b540a3847b0271051e09285f1028e0b0c3734147824a331c09cca6907d2296a092ca610a82229208fca5f024a047c09c89a6823f3a2408f41398a9a2292015c2c3005504960878a6a823f29a42a388a481a325b4452826d04420a2453480d114b60b0c55b8ab5009631b4414404b8af606bc775804a81a322941618bc30dce24ec2f8808d807a2982036c2bf005501ae2a88a6880d314cc685406788ea0024648404b8d22057a00fc5e503ed004e247872a801f047c070874d001e1c2400f811f0a7e1f140098767177a152c2aa87cd0f7e1df418e800900961bba009c551023d003e036801300d21a14338800f00ce01ac0468139001e1d446848728811b30a40a4406d802601a4342801f001e019c03584a1150601b4046875c80db003c033806b0eaa285c4654013803e0864560806903ce34340f08147052e01b4254877f0e26004c13082f901a101b603481e1028e0a5c0f3829b003e343408f81e90ce20534011806d0bbe13f43e28531024901b614f806c829b007c10c8ac102b634820a3c01f020e0e4a036c00f023e150c39781f91a121eb2034c7970da601a40368cfd0f55) (q (ReplayFast.packedGroup 6 0x2ac2788047009a0e3c03c86f70df61b0436c8bb70096039401b810f07ea02dc266840a816300c47948219004a183c16a80b103d2048c08685e3010502c60f480eb1e520094307812303be025e2b88083808e017c1de803480632c5404182e305063ca401840838b1e2644313809700123ca404182e4807b16942df401d9e52066c00e8d6b003a163c01e80091322020e15a8dc7018e3a1201ec19b003a3ca470b8082803b02c4794801d0336163c15a82e5069605c4032401d807a02c40cd8f290b1e0744062813304760b1c00e40b1807a066c794858f18da074406280c9047607844f682c703d20a5c1a581e70fc6308409180e7026a003405c84fb01620134012803701ae103a01ec6270b1e37ec26c84e1039a1712005c00b00790496005814e8247002c549412180160532081c00b0205045600581368163002c05840678016019a022c00b008904460058a9c821f002c191410d801611d2084c00b04f103f6005822c81ef002c13140d38016034a024c00b009103a600580fc81c7002c22640e1801623ba06bc00b1d29033e00586fc8187002c76240ab80162962053c00b0f9d025600589808103002c4e8407580162762038c00b13dd01b600588cc80c3002c490405f8016261202bc00b154901360058a068097002c52b404780162a0201fc00b12a100de0058a3a806b002c41d4033801621b2012c00b1545006600580e31d7a2a4a00ac92500170054019804d0032161400584a50c2607b40f28025007e0cec0e38c4300e202ac12f40258032013400a81e90016079425280251e36119a012c3bf0031002e019804d003217fc00a81e900be16140058bd70676071c62181090c59002e046800b004a114c01a89d4804b17fc00a8033003207a402f808d001616140268443004a011a005c035002a006405387090d7e002c01b8d99027a14fc519403781ce012c01a80a70e121afc01b404b8096015c14b82cb05ee007202bc0570029012e00a804b00af055c2ff8015006600640f4805f009a04f40748a27007e238a025c033003217fc00a81e900be05fc25584a9008f238c513403780321a5418d83be803b0a5c15a834a80331e4402580e1002a00cc02b80190b063cb400e82c90a4609f4481826104b200dc1a68505008e044200cc0330b0600547438f371e5a006400e8863021a0b342ee85d902e605e469880cf0cba2b7a02bc04b002a00cc02b8f37003a0b2416682f502ee0a5a02bc04b002a0074327404b81c200540198791022a164a011c0230116006201cce390c5222e200ac0e1007200d400580150012284a00ac03903d2005401a81e503da1b8c026800b025614fc04a8035001625e441c891914f212242244015806600e40f68585009a00542414039806a002c0878945150e01b4030403580660384061803901c20204025805700ea035c23c803481af00e407080570066012c290815909fa3d943c780d6818713f418b878f07e63092025c07501c200e401982dd00961d6203ac0390066015c03a80c301ee073c16640f792021042061c039006601d416f815080eb00cc03a803901c2015c29180c302b212ac0e140c381c200e4019810f010201d417281230b0e0cf4179857880eb13f404d80a5043617a202bc0e1006613f46e685ab00ae08642ae852280af00cc6e685ab043213f40708d0d0a4604841cf404b821e012a02ac5df193a298c703404b93f20f9c548403980aa00cc2c285ff009a07a47268cf91b8a00e402b807500960eba03ac1e5006607b42c2804d00ea2a5a02bc0330b0a013403a81e903da079401c802700aa005406185851b8a3934144804b0126072c23c81bf039101560be803280a707b40f280528053124c046400b80660134092812d0bfe002c02a88cb00be00a202ac125077e049407b833b07ce2232005c0e1024a03dc2658057119614dc02a83bf1186285444c831b0186114c402800b1145015e437812d109e049427b858501ee17fc2f0805f1b66015c7a080930fda0c6c44c888d035e01dc039845300b504b60f4812482570a6c20b40f7821e22ec070812b006601340f481e509ee22c407b80091196226429b83bf1362230c18d804b05da1fb439688a28257013409281e903da07944588053802a106c02980d6824b043c45d405380120054029854908ce1d2c1298ec7195e049208ec333025903ee253873e80f701ec09580d5873616841ef40b993ca047439b40a781c2029a04fc0b90119010661480fb0a120714239809f03ba1b1c02080d508090496232838480970cc427b858503ca03a4038810d0096130a012c4a901d6106423880250a0a04920acc543024500f614c803d153905460e782c8829f0b3c3ad80fd179623ba02dc05b155d05362b68991044d04ee15f813a825b0d1c0964103930a20ec46685e3011a0b64249810309462a0c55285770b2e3402081c985008a20ec046849305b223341688103154a3cac2f54141973a2e642408b48827b28bc026c00d009904de2a38aa482571624686821900f60c9c0cc412583ae0432026c033010200ac2aa854f009a232a020c4731e9a1b1c04f86730bba0d44020856b043a0f6a040c0330bfe0202091c0611289030e2c28f570185046610c85890592148c13e8261069904561408a8b043227b40bc82cc81571f4416482cb04360554055410989b6) (ReplayFast.packedGroup 6 0x2343088079041a3bb415f80e3002a00a407e8bd08063232c030875b0129001e003831d002a001c06b808d0c2213dc2c18003010e03746d9831b006e00d403b804c800f000c00380091796019c018803b01ad00c609180290036034c07e8058800f001c1ff8f2d00433034010821f02b5001e0188003022200f40318007181a022c01181e501be036c39382fb0e8a3d4a031c02500da018c2ba801480c703f4061801d006e00d400a805f16f60d2201ec0cd024500c600d862900c6048c068801b0c52018c094803d012600c201ec6290b1a386c01e806b092a1e0201dc5f7000600ea031c0030012369406e84ac80b3009406180588007018c001807501d9018e00180631bea040409c40038202181c0318d9d1a6603dc23181011a4a186c0318d9d0b16181c001811300fa050c0a2843b033a0bf42e4407d8202045c1d3407580c6006a010c02101e5018e147810100ea181c22f8c3100c601f461180fc80fb181c22f8c310052048c08884ef01d6018c070807d0ef6023418d861106f501f622f8c310c0e048c08884ef01d6018c07083fb184601f418d8e7a80fb1434379869700da005402f804518f901e65608e6080eb117c697834107f61e4c6cf40718026161400b406f8c3a005a032c1e90029005e48080550066017c02a804100ae09c40468017006e123c2f286110e55010601680bd0025005e254801303da18bc065828f020e0cdc0f2801b04bd004e04686110026005c055890100aa048c2bf85e300be0b3c3ad806c80670b3c02f4017805a00cc0208111002e07ba020c01312022e2c316802d09c60042019c01319ca159200bc013008200dc046861112022e2c316802d00220154091857f0bc6005c0108a85043a1c7c0a5838d00f20b3c29a8032808324040098ce5005a004402083fb1a2e01bc158860500420f8a020c90100262e2c316802d002212fc06a801312022e2c316802d0022010400b8505150a08740aa80bf1d3a0c8403f8074808300b4009801100e224045c5862d07c6054c2ee80850b62019403a40139202004c00c804d011a1244308806d00aa048c2f1802d024a017a009c99100ae0154242805f04e20b3c04686110246178c0208013006d0106016804080f3123c5e940198c3200b42c3801880df3a9c15881530a5a02fc5424055802a00b605c8abf12021294037815502ae01e41638081004a162401682e100fa27b432c895b0146156c2fc810b00a900b62c48d6b0e3200b2040c06f0172240403c82c7011a05540a581e9024602046b58dbf011202c4078804d00960fdc09f408981722afc02b408183d2048c0378157011a052c05c8abf021602d4058805680f302e4040807907e23d3203cc081059202e4037808d029607a4091820d043200942788079042a1654044811d17d50206037808d029602e40f481231a1a0b24012820d09e20204085807980f21bec36c8bc7009902061fa803680df0b2c05c806f01022f3426f8776810302e403780a103d2048c690802509e212bc0468081059a083410a807905361bec01b86d9016e0132040c0b901421294389808081431294798408181722afc0f4890100de06a40918d4305220444297805680df02e40508f4d0172042c05c81c5019202e448084a5030205fc07380d91a8601bc05c81e902420234091807d059a009410684f100f21bdc37d86c10d5e02bc0408491068901e603c804c81b307a40878122819302e40dd80b9094a04140c040a181722afc0f485db0bba0b346908213042a028464282e31d2222fa050cd210bba176c04680b9157e24040f48d430142032406c831107fa22fc091810f02820a7429440d981720b3410a8233094a049a064c3150749028616684a50b2a022405088c117d502d605a800c817307a409180d9048e013406480051e5603d401284f1011a0b2c0ab81e705921aa4106849700f202e4337804a81f7011c1f3804c81630134058803681cb001416540c9848e0324026402d805a074a06cc1e901af048c068c111019b14d403640c980ae0f9c02340c7802a15ec02b407b80f601b2043c111010e01b2062c0c510b2251c2a38940818b031429d853512850316465852f10ad02e602384b10095003e007806c80ef179403b40b187ea04fa015c36d0055025e1bf802a810f1504015407b8a9a00aa03ac4a901b101c6281831880d718a4400406581360962024c49106e900c6314801b0caa04ec7b287a709b500a60148034804f0014686401d80360112002c005004a025c0f481230ae2178c307803105aa3ca400e82290105007604b874f004e025c00281e90246009400e80311e52163c0668725059a0c6c0468049029635dc17786eb00e21dbc03a4027812e0074794858f18520332002c097003a3ca42c780b1037a02e403d811b048e00140328522800b01ac04383b9004e03ec06d80048173163c1418d588163025c3a78f290b1e164c0684097812e00c450a801d1e52163c0f48123011a02c4291811900ca009403784f1017102c670b80b081730134087844e8163007404b8f290b1e03341928dc6812f00c416a8f29011a18440f4812303be091c0588097004902c679481e90246091c081401d81620864012860f058e00c400e82d51e5207a409185e30ae2020c3bb80ce8163086401282c7041a00c400e8f29016207a43bb8123011a))) (q (ReplayFast.packedGroup 5 0x14bc0018a4f14f211143038894801700041038b3080133014001400783fe230a002c003000a006c00682c3052e03bc00380991961001e04b802b00060b0c57940059866000e0028003051e001c00480cf000a06c40014007800600140d88003000a0a3c02680ff00ad00160098007000a002c01a8015009a001c02f81230bc601a43cf826d00d9002e091800301d601ea003cc230007000c003800b00da151c091800f00a6006a007c06d000e14ec08880030036151c0918e4d01f5002e036800703d2151c091400780da015c003800f002200fc0018629001e0c0400587a712c100460078011001600fa008c0030c52003c18087a70981003e001801b1e5238e4011898705b600e2003c2bf0007000c02b8037001e00d402f82d10bca003c0148003000e038c034872b0029003e70b8017003200b40388011002607b417d80f9038a026c0478cf4800700140018bcb002a0074061805f0006007c2c68a15001e00dc03685e50dd21a4463e80170089007650a805f0006007c0078015006e01b42f2826d003a2b9c046820d0c222f4200ec06d00be000c00f8111003a14d4091401d806e179400a800f1e86007401a809f0d2100767a18f6100da007463e401f81fa12ac0104003804a03f4036800f009a017c00a8037006a01cc00180930096007c0048047008a111463e869100b62dea00fc04d00e6017c1368037001e048c087855f19061a2c2e8801e804b01bc010c041002618646d2400f8042003c2c08014801f003c0264021801e01342be81e90245003e00781230afe00540108f290009003e00781e90005003e00780250aea0192010c02100ad003e010805700123d8423f844b1ec2003400d890905ba003c088802716fa07d401f40279ec20422010c577024607a42db80c6802301c40168010800b0234019814b004e0094003800503d2048c164820d004200c40268571009100860168021000e2f2c0f481230bc600cc0a5802d0052009c0128571000a0b2410684f11a5200ec1c880c3025e0ea41108047005202ec30b8675096600d402f80a7008a020c68381691d5e0934059403b87ee0fd401d804a806703940034027804e001e0f48007024500c60168021806a0b4402f4007822a01b2001c00700e20044048800700e2004400b861d004a004c2c585910c32015401d85e50066183c0018469038a015c01b804d09ce126c38b84af011a307c05b4007800e0084018403b800600da018c11100ae14ec036402187fe001c01480030246077c074803b0186008407e80310a8e01b2010c03b0dc217dc01085df0a0213a463740218806008201dc00701d2000c0ef84fd15ca) (q (ReplayFast.packedGroup 4 0xc0098015003a293c00b80050022002c000800d0c0e11f45c88019088a2e0c4af8275146100060018013002a007400b8011040600040278005001224f40f881f3013a002453a800b12de09d45c18e9b0d2602a41468659051208bc5ca84c7015a2d641108b8107a236e41088b92803b005c0088013040600040028015001229e40018c3d08d61b44005801900a206e40988c2c8033002c32c81b8802f004c4618015800a005477a8002802b000c28a80110016005c00c82c50e2a00542d9827d07ba0c1200ac019002a005a00dcb3b175210945d3401580060b1400885150406000400580091b4e16bc0a38014802f000c28a801708fa000c008800b00120b1438a85b3148e09f41ee801a802f000c00b847d0006004428a82030002002c00482c5028e369a00dcb93099a2e4200cc47d0005005e00180110a2a080c000800b001237845238da708fa000c00082c5005e133c172819b16b614745ae4015800200bc6f084251609004e0018eb10009004600180a5001a0a5c6a18c331e5d003602e80028017000c005800d1d62000c00582d50bea32e4155400f857a0032005c003000a11f4001829700860b5416481d70596036c002800b08ce18dc76a860c8017000c16a82cb0d42355c5f682c9023e1c540ed8009018a2cdc00588cb1176) (ReplayFast.packedGroup 2 0xc1618003001e000c0028e7f0006000400280150022181c006847d1d6216bc481827d05ca30bc14685b303420a5c5608c0f01de13a40a48a4f0036002c004800680173bb42338cda8013002406082eb088a2e144bc82751535000600180051cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21876 : (runProg 6 (evenMask 217) (s21876,get4 s21876 0) p21876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h40 h52 h63 h64 h69 h76 h82 h84 h90 h93 h94 h99 h104 h109 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s21876 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4995,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R (R Z5749 u63 63) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u121 Z2123 121),(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z289,(R Z5138 u84 84),Z289,Z289⟩,⟨Z1223,(R (R Z5852 u63 63) u127 127),Z1223,Z1223⟩,Z2310,Z3501⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5288 u109 109),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R Z1653 u94 94),(R Z6866 u99 99),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2548 121),Z3830⟩,⟨⟨(R Z702 u94 94),Z5650,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1859,(R Z7643 u28 28),Z1859,Z1859⟩,(R u62 Z2792 62),Z4518⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5022,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5770,Z1076,Z1076⟩,Z2189,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z328 71),(R Z5162 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1377,(R (R Z5870 u63 63) u127 127),Z1377,Z1377⟩,(R u126 Z2386 126),Z3644⟩,⟨⟨Z535,Z5310,Z535,Z535⟩,⟨Z1726,(R Z7154 u99 99),Z1726,Z1726⟩,Z2657,Z3878⟩,⟨⟨(R u71 Z745 71),Z5678,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1920 u69 69),(R (R Z7751 u28 28) u99 99),(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2854,Z4614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5063 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5798,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2240 u99 99),Z3357⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5185 u84 84),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u90 Z1433 90),Z6735,(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R Z2449 u109 109),Z3710⟩,⟨⟨(R u76 Z593 76),Z5494,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1753,(R Z7272 u99 99),Z1753,Z1753⟩,(R u52 Z2676 52),(R Z4162 u84 84)⟩,⟨⟨Z794,(R (R Z5704 u63 63) u127 127),Z794,Z794⟩,(R Z1972 u104 104),(R Z2926 u116 116),Z4702⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5117 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u71 Z1175 71),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2271,Z3424⟩,⟨⟨(R u65 Z428 65),(R (R Z5257 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1590 93),Z6814,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2493,Z3757⟩,⟨⟨Z654,Z5618,Z654,Z654⟩,⟨Z1791,(R Z7568 u28 28),Z1791,Z1791⟩,Z2761,Z4334⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5728 u109 109),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,(R u40 Z2038 40),(R u62 (R u57 Z2966 57) 62),(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5001 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u52 Z980 52),Z5754,(R u52 Z980 52),(R u52 Z980 52)⟩,Z2151,(R Z3120 u122 122)⟩,⟨⟨Z293,(R Z5145 u84 84),Z293,Z293⟩,⟨(R Z1230 u84 84),Z5857,(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2320,Z3531⟩,⟨⟨Z493,Z5294,Z493,Z493⟩,⟨Z1659,Z6909,Z1659,Z1659⟩,Z2560,Z3859⟩,⟨⟨(R u7 Z710 7),Z5659,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z7714 u99 99),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u126 Z2807 126),Z4554⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z5774,Z1100,Z1100⟩,Z2204,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z332 71),(R Z5173 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1388 u89 89),Z6043,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R u126 Z2393 126),Z3661⟩,⟨⟨(R u76 Z575 76),Z5445,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1735,(R Z7192 u28 28),Z1735,Z1735⟩,(R (R Z2663 u99 99) u116 116),Z4055⟩,⟨⟨(R u71 Z751 71),Z5689,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1924,(R Z7767 u28 28),Z1924,Z1924⟩,Z2863,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5069 u84 84),Z88,Z88⟩,⟨(R u7 Z1145 7),Z5804,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2245,Z3375⟩,⟨⟨(R u71 Z365 71),(R Z5190 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z6744,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R (R Z2453 u109 109) u127 127),Z3725⟩,⟨⟨(R u76 Z598 76),(R (R Z5502 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1757,(R Z7354 u28 28),Z1757,Z1757⟩,(R u52 Z2680 52),(R Z4182 u84 84)⟩,⟨⟨(R u76 Z801 76),(R Z5709 u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,(R Z1976 u104 104),(R (R Z2930 u104 104) u116 116),Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5123 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1189,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1189,Z1189⟩,(R u76 Z2275 76),Z3441⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z5262,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1614,(R Z6832 u99 99),Z1614,Z1614⟩,(R Z2504 u104 104),Z3763⟩,⟨⟨Z675,(R Z5626 u109 109),Z675,Z675⟩,⟨Z1822,Z7585,Z1822,Z1822⟩,(R Z2769 u125 125),Z4462⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z5732,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u40 Z2047 40),(R u57 Z3020 57),(R Z4918 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5009,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5759,Z1046,Z1046⟩,Z2171,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z297 u69 69),(R Z5150 u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u57 Z1250 57),(R (R Z5861 u63 63) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨(R Z518 u12 12),Z5301,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u65 Z1694 65),(R Z6961 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u82 Z2605 82),Z3864⟩,⟨⟨(R u7 Z720 7),Z5663,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1885,(R Z7737 u28 28),Z1885,Z1885⟩,(R u126 Z2815 126),Z4578⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5041 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,Z5780,Z1105,Z1105⟩,Z2221,Z3319⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1393 u89 89),(R Z6409 u28 28),(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2402,Z3689⟩,⟨⟨(R u76 Z583 76),(R (R Z5453 u63 63) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1741,(R Z7238 u28 28),Z1741,Z1741⟩,(R u52 Z2668 52),Z4114⟩,⟨⟨Z778,Z5695,Z778,Z778⟩,⟨(R u40 Z1937 40),(R Z7822 u99 99),(R u40 Z1937 40),(R u40 Z1937 40)⟩,(R Z2875 u127 127),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5091 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),Z5812,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2253,Z3384⟩,⟨⟨(R u1 Z389 1),Z5235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u62 Z1516 62),Z6768,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u40 Z2463 40),Z3733⟩,⟨⟨(R Z625 u29 29),(R (R Z5508 u63 63) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1761,(R Z7416 u99 99),Z1761,Z1761⟩,(R u52 Z2684 52),Z4227⟩,⟨⟨Z808,Z5715,Z808,Z808⟩,(R u40 (R u7 Z1987 7) 40),(R u57 Z2942 57),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨Z263,(R Z5127 u84 84),Z263,Z263⟩,⟨Z1197,(R (R Z5842 u63 63) u127 127),Z1197,Z1197⟩,Z2279,Z3452⟩,⟨⟨(R u76 Z470 76),(R (R Z5267 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6840 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u57 Z2512 57),Z3782⟩,⟨⟨Z680,(R (R Z5637 u63 63) u127 127),Z680,Z680⟩,⟨Z1827,(R (R Z7590 u28 28) u99 99),Z1827,Z1827⟩,(R u62 Z2777 62),Z4478⟩,⟨⟨Z919,(R (R Z5737 u63 63) u127 127),Z919,Z919⟩,Z2083,(R u121 Z3046 121),Z4934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5015,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1058 93),(R Z5766 u109 109),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R Z2185 u122 122),(R u126 Z3201 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z5866,Z1341,Z1341⟩,(R u62 Z2364 62),Z3620⟩,⟨⟨(R u76 Z525 76),(R (R Z5306 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1706 u99 99),Z7024,(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R u52 Z2620 52),Z3874⟩,⟨⟨(R u71 Z736 71),Z5670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1898,(R Z7742 u28 28),Z1898,Z1898⟩,Z2826,Z4594⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5050 u63 63) u127 127),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1121 82),(R (R Z5787 u63 63) u127 127),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R Z2236 u99 99),Z3351⟩,⟨⟨(R u7 Z340 7),(R Z5181 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1426 76),Z6718,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2426 u63 63),Z3694⟩,⟨⟨(R u76 Z588 76),(R (R Z5480 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1749,(R Z7254 u28 28),Z1749,Z1749⟩,(R u52 Z2672 52),(R Z4142 u84 84)⟩,⟨⟨(R u76 Z785 76),Z5700,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1957,(R u52 (R u40 Z2884 40) 52),Z4682⟩⟩,⟨⟨⟨Z141,(R Z5097 u84 84),Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5821 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2264 u12 12),Z3413⟩,⟨⟨(R u65 Z415 65),Z5253,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1559,(R Z6786 u99 99),Z1559,Z1559⟩,Z2484,Z3739⟩,⟨⟨(R u93 Z637 93),Z5608,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1773,(R Z7444 u28 28),Z1773,Z1773⟩,Z2735,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5723,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R u71 Z2018 71),(R u121 Z2955 121),(R Z4909 u84 84)⟩⟩,⟨⟨⟨Z270,(R Z5134 u84 84),Z270,Z270⟩,⟨Z1210,(R (R Z5846 u63 63) u127 127),Z1210,Z1210⟩,(R u76 Z2286 76),Z3470⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5279,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1639,(R Z6845 u28 28),Z1639,Z1639⟩,(R u121 Z2541 121),Z3806⟩,⟨⟨Z687,(R (R Z5646 u63 63) u127 127),Z687,Z687⟩,⟨Z1833,(R Z7596 u28 28),Z1833,Z1833⟩,(R u62 Z2786 62),Z4506⟩,⟨⟨Z958,(R (R Z5742 u63 63) u127 127),Z958,Z958⟩,(R u57 Z2099 57),(R u121 Z3059 121),Z4988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4998,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z968 u84 84),Z5750,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u121 Z2125 121),Z3107⟩,⟨⟨Z290,(R Z5139 u84 84),Z290,Z290⟩,⟨Z1224,Z5854,Z1224,Z1224⟩,Z2316,Z3519⟩,⟨⟨(R u90 Z483 90),(R Z5289 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1654 u94 94),Z6871,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2550 121),Z3835⟩,⟨⟨(R Z703 u94 94),(R (R Z5651 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z7688 u28 28),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,(R u126 Z2800 126),(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5026,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5771,Z1079,Z1079⟩,Z2194,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1385,(R (R Z5871 u63 63) u127 127),Z1385,Z1385⟩,(R u126 Z2388 126),Z3645⟩,⟨⟨Z545,(R (R Z5311 u63 63) u127 127),Z545,Z545⟩,⟨Z1729,(R Z7178 u28 28),Z1729,Z1729⟩,(R (R Z2660 u99 99) u116 116),Z3879⟩,⟨⟨(R u71 Z746 71),(R (R Z5679 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1921 u69 69) u109 109),(R (R Z7753 u28 28) u99 99),(R (R Z1921 u69 69) u109 109),(R (R Z1921 u69 69) u109 109)⟩,Z2855,(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5064 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1137 7),Z5799,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2242,Z3359⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z6737,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,(R (R Z2450 u109 109) u127 127),Z3712⟩,⟨⟨(R u76 Z594 76),Z5496,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1754,(R Z7274 u99 99),Z1754,Z1754⟩,(R u52 Z2677 52),(R Z4166 u84 84)⟩,⟨⟨(R u76 Z795 76),Z5705,(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z1973 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5118 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1182,(R Z5832 u109 109),Z1182,Z1182⟩,(R u76 Z2272 76),Z3425⟩,⟨⟨(R u65 Z431 65),Z5258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),Z6815,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2501 u104 104),Z3759⟩,⟨⟨Z663,Z5619,Z663,Z663⟩,⟨Z1818,(R Z7578 u28 28),Z1818,Z1818⟩,Z2764,Z4342⟩,⟨⟨(R u82 Z897 82),(R Z5729 u109 109),(R u82 Z897 82),(R u82 Z897 82)⟩,(R u40 Z2041 40),(R u62 (R u57 Z2970 57) 62),(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5002,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u52 Z989 52),Z5755,(R u52 Z989 52),(R u52 Z989 52)⟩,Z2157,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R Z294 u69 69),(R Z5146 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1231 u84 84),Z5858,(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2348,Z3534⟩,⟨⟨Z509,(R (R Z5297 u63 63) u127 127),Z509,Z509⟩,⟨(R u1 Z1663 1),(R Z6910 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u52 Z2572 52),Z3860⟩,⟨⟨(R u7 Z713 7),Z5660,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z7717 u99 99),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,(R u126 Z2809 126),Z4562⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5036,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1101 u18 18),Z5776,(R Z1101 u18 18),(R Z1101 u18 18)⟩,Z2207,(R u126 Z3306 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5174 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1389 u89 89),Z6057,(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u126 Z2394 126),Z3663⟩,⟨⟨(R u76 Z576 76),Z5447,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1736,(R Z7195 u99 99),Z1736,Z1736⟩,(R (R Z2664 u99 99) u116 116),Z4082⟩,⟨⟨Z758,Z5691,Z758,Z758⟩,⟨(R u40 Z1925 40),(R Z7799 u99 99),(R u40 Z1925 40),(R u40 Z1925 40)⟩,Z2864,(R (R (R Z4647 u63 63) u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5070 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5806 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2247,Z3376⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z6753,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,Z2454,Z3727⟩,⟨⟨Z599,(R (R Z5505 u63 63) u127 127),Z599,Z599⟩,⟨Z1758,(R Z7359 u28 28),Z1758,Z1758⟩,(R u52 Z2681 52),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z802 76),Z5710,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u40 (R u7 Z1981 7) 40),(R u57 Z2935 57),(R (R Z4726 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5124 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1191,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1191,Z1191⟩,Z2276,Z3443⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z5264,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6833,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R Z2505 u104 104),Z3775⟩,⟨⟨Z676,(R Z5630 u109 109),Z676,Z676⟩,⟨(R u40 Z1823 40),Z7587,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2770 u125 125),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u82 Z909 82),Z5734,(R u82 Z909 82),(R u82 Z909 82)⟩,(R u40 Z2052 40),(R u57 Z3021 57),(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5010,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1051 93),(R (R Z5760 u63 63) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2177,(R u62 Z3183 62)⟩,⟨⟨(R Z298 u69 69),(R Z5151 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1251 57),(R (R Z5862 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u62 Z2358 62),Z3616⟩,⟨⟨Z519,(R (R Z5302 u63 63) u127 127),Z519,Z519⟩,⟨(R u65 Z1695 65),Z6970,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2607 u116 116) u122 122),Z3866⟩,⟨⟨(R u7 Z723 7),Z5665,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,(R Z7738 u28 28),Z1888,Z1888⟩,(R u126 Z2816 126),Z4582⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5044,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1108 82),(R (R Z5782 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2222,Z3326⟩,⟨⟨(R u7 Z337 7),(R Z5178 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1421 90),(R Z6411 u28 28),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2405,Z3690⟩,⟨⟨(R u76 Z584 76),(R (R Z5463 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1743,Z7244,Z1743,Z1743⟩,(R u52 Z2669 52),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z779 u12 12),Z5696,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u40 Z1940 40),(R Z7827 u99 99),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R Z2876 u127 127),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5092 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5813 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2254,Z3385⟩,⟨⟨(R u1 Z392 1),Z5244,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u62 Z1520 62),(R Z6769 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u40 Z2472 40),Z3735⟩,⟨⟨Z626,Z5596,Z626,Z626⟩,⟨Z1762,Z7420,Z1762,Z1762⟩,(R u52 Z2685 52),Z4242⟩,⟨⟨(R u1 Z823 1),(R (R Z5716 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),(R u57 Z2943 57),(R (R Z4731 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5128 u84 84),Z267,Z267⟩,⟨Z1199,Z5843,Z1199,Z1199⟩,(R u76 Z2281 76),Z3456⟩,⟨⟨(R u90 Z472 90),Z5273,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z6841 u28 28) u99 99),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨Z682,Z5640,Z682,Z682⟩,⟨(R u40 Z1829 40),(R Z7591 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u62 Z2780 62),(R Z4482 u109 109)⟩,⟨⟨Z922,Z5739,Z922,Z922⟩,(R u57 Z2086 57),(R u121 Z3047 121),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5016,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2186 u122 122),(R u126 Z3202 126)⟩,⟨⟨(R u71 Z321 71),(R Z5158 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1358,(R (R Z5867 u63 63) u127 127),Z1358,Z1358⟩,(R u62 Z2365 62),Z3633⟩,⟨⟨(R u76 Z526 76),Z5307,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1712,Z7096,Z1712,Z1712⟩,(R u52 Z2623 52),Z3875⟩,⟨⟨(R u71 Z739 71),(R (R Z5671 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1900,(R Z7744 u28 28),Z1900,Z1900⟩,Z2832,Z4598⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5056 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R (R Z5788 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2237 u99 99),Z3352⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1427,Z6720,Z1427,Z1427⟩,Z2432,Z3696⟩,⟨⟨(R u76 Z589 76),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1750,(R Z7256 u28 28),Z1750,Z1750⟩,(R u52 Z2673 52),(R Z4146 u84 84)⟩,⟨⟨Z788,(R (R Z5701 u63 63) u127 127),Z788,Z788⟩,Z1968,(R u40 Z2888 40),Z4683⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5099 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1171 71),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2267 u12 12),Z3417⟩,⟨⟨(R u65 Z418 65),Z5254,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1580 93),Z6807,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2486,Z3741⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5610,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1787,(R (R Z7446 u28 28) u99 99),Z1787,Z1787⟩,Z2740,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z5724 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2019 71),(R u121 Z2956 121),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z271,(R Z5135 u84 84),Z271,Z271⟩,⟨Z1212,(R (R Z5849 u63 63) u127 127),Z1212,Z1212⟩,(R u76 Z2287 76),Z3471⟩,⟨⟨(R u76 Z479 76),Z5282,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1640,(R Z6849 u99 99),Z1640,Z1640⟩,(R u121 Z2542 121),Z3808⟩,⟨⟨Z689,Z5647,Z689,Z689⟩,⟨(R u52 (R u40 Z1835 40) 52),(R Z7612 u99 99),(R u52 (R u40 Z1835 40) 52),(R u52 (R u40 Z1835 40) 52)⟩,(R u62 Z2787 62),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z961,Z5744,Z961,Z961⟩,(R u121 Z2112 121),(R u121 Z3060 121),Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4999,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R (R Z5751 u63 63) u127 127),Z976,Z976⟩,(R Z2131 u109 109),(R (R Z3118 u116 116) u122 122)⟩,⟨⟨Z291,(R Z5141 u84 84),Z291,Z291⟩,⟨Z1228,Z5855,Z1228,Z1228⟩,Z2318,Z3528⟩,⟨⟨Z484,(R Z5290 u109 109),Z484,Z484⟩,⟨(R Z1655 u94 94),Z6902,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2551 121),Z3854⟩,⟨⟨(R Z704 u94 94),(R (R Z5652 u63 63) u127 127),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z7693 u28 28),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u126 Z2803 126),Z4546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5027,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1097 u18 18),Z5772,(R Z1097 u18 18),(R Z1097 u18 18)⟩,Z2196,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,(R (R Z5872 u63 63) u127 127),Z1386,Z1386⟩,(R u126 Z2390 126),Z3647⟩,⟨⟨(R u76 Z573 76),(R (R Z5312 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1732,Z7189,Z1732,Z1732⟩,(R Z2661 u116 116),Z3881⟩,⟨⟨(R u71 Z748 71),(R Z5685 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1922 u69 69) u109 109),(R Z7763 u28 28),(R (R Z1922 u69 69) u109 109),(R (R Z1922 u69 69) u109 109)⟩,Z2857,(R (R Z4619 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5067 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5800,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2243,Z3372⟩,⟨⟨(R u71 Z362 71),(R Z5187 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1439 76),(R Z6738 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R (R Z2451 u109 109) u127 127),Z3713⟩,⟨⟨(R u76 Z596 76),(R (R Z5498 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1755,(R Z7322 u28 28),Z1755,Z1755⟩,(R u52 Z2678 52),(R Z4170 u84 84)⟩,⟨⟨(R u76 Z797 76),(R (R Z5706 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z1974 u104 104),(R Z2928 u104 104),(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5121 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1183,(R Z5833 u109 109),Z1183,Z1183⟩,Z2273,Z3427⟩,⟨⟨(R Z436 u89 89),(R Z5260 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1604 u127 127),(R Z6822 u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2502 u104 104),Z3760⟩,⟨⟨Z666,Z5622,Z666,Z666⟩,⟨(R u40 Z1819 40),(R Z7581 u99 99),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2766 u125 125),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R Z5730 u109 109),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,(R u40 Z2042 40),(R u62 (R u57 Z2971 57) 62),(R Z4916 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5005,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5757,Z1023,Z1023⟩,Z2159,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R Z295 u69 69),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1233 u84 84),(R (R Z5859 u63 63) u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u62 Z2351 62),Z3550⟩,⟨⟨Z512,Z5299,Z512,Z512⟩,⟨(R u1 Z1672 1),Z6911,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2585 u18 18),Z3861⟩,⟨⟨(R u7 Z714 7),Z5661,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,Z7729,Z1871,Z1871⟩,(R u126 Z2812 126),Z4566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5037,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u18 18),Z5777,(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2212,(R Z3315 u127 127)⟩,⟨⟨Z334,(R Z5175 u84 84),Z334,Z334⟩,⟨(R Z1390 u89 89),(R Z6063 u28 28),(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R Z2396 u109 109),Z3665⟩,⟨⟨(R u76 Z579 76),Z5451,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1739,Z7216,Z1739,Z1739⟩,(R Z2665 u99 99),Z4086⟩,⟨⟨Z768,(R (R Z5692 u63 63) u127 127),Z768,Z768⟩,⟨(R u40 Z1928 40),Z7812,(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R Z2872 u127 127),Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5071 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),Z5808,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2248,Z3380⟩,⟨⟨(R u71 Z368 71),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z6754 u28 28),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u40 Z2459 40),Z3729⟩,⟨⟨(R Z620 u29 29),Z5506,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1759,Z7412,Z1759,Z1759⟩,(R u52 Z2682 52),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z803 76),Z5713,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u40 (R u7 Z1984 7) 40),(R u57 Z2936 57),(R (R Z4727 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5125 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1193,Z5838,Z1193,Z1193⟩,(R u76 Z2277 76),Z3445⟩,⟨⟨(R u76 Z467 76),Z5265,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z6836,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R Z2506 u104 104),Z3778⟩,⟨⟨Z677,(R (R (R Z5631 u63 63) u109 109) u127 127),Z677,Z677⟩,⟨(R u52 (R u40 Z1824 40) 52),(R Z7588 u28 28),(R u52 (R u40 Z1824 40) 52),(R u52 (R u40 Z1824 40) 52)⟩,Z2772,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z910 82) 90),Z5735,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,(R u40 Z2053 40),(R u57 Z3022 57),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5011 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1054 93),(R Z5761 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2180,(R u62 Z3193 62)⟩,⟨⟨(R u7 Z317 7),(R Z5152 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5863,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u62 Z2360 62),Z3618⟩,⟨⟨(R u76 Z522 76),Z5303,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R Z6985 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2613,Z3868⟩,⟨⟨(R u7 Z725 7),Z5667,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,(R Z7740 u28 28),Z1893,Z1893⟩,(R u126 Z2818 126),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5046 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1109 82),Z5784,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2228,Z3328⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5179 u84 84),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z6493 u28 28),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,Z2406,Z3691⟩,⟨⟨(R u76 Z585 76),(R (R Z5472 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1744,(R (R Z7250 u28 28) u99 99),Z1744,Z1744⟩,(R u52 Z2670 52),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z5697 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1949,(R Z2877 u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5093 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5815 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2256,Z3390⟩,⟨⟨(R u1 Z398 1),Z5245,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z6772 u99 99),Z1553,Z1553⟩,(R Z2477 u64 64),Z3737⟩,⟨⟨(R u93 Z628 93),(R (R Z5597 u63 63) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1763,(R Z7437 u99 99),Z1763,Z1763⟩,(R u52 Z2686 52),Z4243⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5718,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u7 Z1992 7),(R u57 Z2945 57),(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5132 u84 84),Z268,Z268⟩,⟨Z1200,Z5844,Z1200,Z1200⟩,(R u76 Z2283 76),Z3458⟩,⟨⟨Z473,Z5274,Z473,Z473⟩,⟨Z1637,(R Z6842 u28 28),Z1637,Z1637⟩,(R u121 Z2535 121),Z3801⟩,⟨⟨Z683,(R (R Z5642 u63 63) u127 127),Z683,Z683⟩,⟨(R u52 (R u40 Z1830 40) 52),(R Z7593 u28 28),(R u52 (R u40 Z1830 40) 52),(R u52 (R u40 Z1830 40) 52)⟩,(R u62 Z2781 62),Z4486⟩,⟨⟨Z926,Z5740,Z926,Z926⟩,(R u57 Z2089 57),(R u121 Z3048 121),(R (R Z4936 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5018,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1067 93),Z5768,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R Z2187 u122 122),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z322 71),(R Z5160 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R (R Z5868 u63 63) u127 127),Z1372,Z1372⟩,(R u62 Z2367 62),Z3635⟩,⟨⟨(R u76 Z529 76),Z5308,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1723,(R Z7097 u28 28),Z1723,Z1723⟩,Z2632,Z3876⟩,⟨⟨(R u71 Z740 71),Z5673,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1903,(R Z7745 u28 28),Z1903,Z1903⟩,(R Z2849 u63 63),Z4602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5060 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5794 u109 109),Z1129,Z1129⟩,Z2238,Z3353⟩,⟨⟨(R u7 Z342 7),(R Z5183 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1430 76),(R Z6721 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2434,Z3707⟩,⟨⟨(R u76 Z591 76),Z5489,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1751,(R Z7265 u99 99),Z1751,Z1751⟩,(R u52 Z2674 52),(R Z4150 u84 84)⟩,⟨⟨(R u76 Z790 76),Z5702,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1969,(R u52 (R u40 Z2897 40) 52),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5101 u63 63) u84 84) u127 127),Z164,Z164⟩,⟨(R u71 Z1172 71),(R Z5825 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2269,Z3420⟩,⟨⟨(R u65 Z422 65),Z5255,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1581 93),(R Z6808 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2487,Z3754⟩,⟨⟨Z652,Z5614,Z652,Z652⟩,⟨Z1788,(R Z7452 u28 28),Z1788,Z1788⟩,Z2741,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5725 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2023 71),(R u121 Z2961 121),(R Z4911 u84 84)⟩⟩,⟨⟨⟨Z287,(R Z5136 u84 84),Z287,Z287⟩,⟨Z1217,Z5850,Z1217,Z1217⟩,(R u76 Z2288 76),Z3472⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5283,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1649,(R Z6856 u99 99),Z1649,Z1649⟩,(R u121 Z2544 121),Z3823⟩,⟨⟨(R Z699 u94 94),Z5648,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u40 Z1836 40),(R Z7614 u99 99),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u62 Z2789 62),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R Z964 u84 84),Z5747,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u121 Z2117 121),(R Z3069 u127 127),(R (R Z4990 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5000,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z977 52),(R (R Z5752 u63 63) u127 127),(R u52 Z977 52),(R u52 Z977 52)⟩,Z2136,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨Z292,(R Z5144 u84 84),Z292,Z292⟩,⟨(R Z1229 u84 84),(R (R Z5856 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2319,Z3530⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1658 u94 94),(R Z6907 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2556,Z3858⟩,⟨⟨(R u7 Z707 7),Z5656,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z7694 u28 28),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,(R u126 Z2806 126),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5033 u109 109),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1098 u18 18),(R (R Z5773 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2198,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z331 71),(R Z5172 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1387,Z5987,Z1387,Z1387⟩,(R u126 Z2391 126),Z3651⟩,⟨⟨(R u76 Z574 76),Z5443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1734,Z7191,Z1734,Z1734⟩,(R (R Z2662 u99 99) u116 116),Z3967⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5686 u63 63) u109 109) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1923 u69 69) u109 109),(R Z7765 u28 28),(R (R Z1923 u69 69) u109 109),(R (R Z1923 u69 69) u109 109)⟩,Z2858,(R Z4626 u109 109)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5068 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1141 7),(R (R Z5801 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2244,Z3373⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1487 93),(R Z6741 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2452 u127 127),Z3716⟩,⟨⟨(R u76 Z597 76),Z5500,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1756,(R Z7346 u99 99),Z1756,Z1756⟩,(R u52 Z2679 52),(R Z4178 u84 84)⟩,⟨⟨Z800,(R (R Z5707 u63 63) u127 127),Z800,Z800⟩,Z1975,(R (R Z2929 u104 104) u116 116),(R (R Z4718 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5122 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R (R (R Z5834 u63 63) u109 109) u127 127),Z1187,Z1187⟩,Z2274,Z3430⟩,⟨⟨Z440,Z5261,Z440,Z440⟩,⟨Z1606,(R Z6829 u28 28),Z1606,Z1606⟩,Z2503,Z3762⟩,⟨⟨Z667,Z5623,Z667,Z667⟩,⟨Z1820,Z7584,Z1820,Z1820⟩,(R Z2767 u125 125),(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u40 Z2044 40),Z3018,(R Z4917 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5006,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1044 u29 29),Z5758,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2161,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z296 u69 69),(R Z5148 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1234 u84 84),Z5860,(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u62 Z2354 62),Z3613⟩,⟨⟨(R Z515 u12 12),Z5300,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1692 65),Z6960,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u82 Z2596 82),Z3863⟩,⟨⟨(R u7 Z716 7),(R (R Z5662 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1879,(R (R Z7734 u28 28) u99 99),Z1879,Z1879⟩,(R u126 Z2813 126),Z4570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5039,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z1103 82),(R (R Z5778 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2216,Z3317⟩,⟨⟨(R u7 Z335 7),(R Z5176 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1391 u89 89),Z6087,(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2401,Z3677⟩,⟨⟨(R u76 Z580 76),Z5452,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1740,(R Z7217 u28 28),Z1740,Z1740⟩,(R u52 Z2667 52),Z4099⟩,⟨⟨Z774,Z5693,Z774,Z774⟩,⟨Z1931,(R Z7820 u99 99),Z1931,Z1931⟩,(R Z2873 u127 127),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5810 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2250,Z3382⟩,⟨⟨(R Z386 u104 104),(R (R Z5221 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u62 Z1515 62),(R Z6757 u99 99),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2461,Z3732⟩,⟨⟨Z621,(R (R Z5507 u63 63) u127 127),Z621,Z621⟩,⟨Z1760,(R Z7413 u28 28),Z1760,Z1760⟩,(R u52 Z2683 52),Z4214⟩,⟨⟨Z804,Z5714,Z804,Z804⟩,(R u40 (R u7 Z1986 7) 40),(R u57 Z2940 57),(R (R Z4729 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5126 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1195,Z5840,Z1195,Z1195⟩,(R u76 Z2278 76),Z3451⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5266,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1630 u64 64),(R Z6839 u28 28),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R u57 Z2509 57),Z3780⟩,⟨⟨Z679,Z5633,Z679,Z679⟩,⟨(R u40 Z1825 40),(R Z7589 u28 28),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u62 Z2774 62),Z4470⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5736,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,(R u40 Z2055 40),(R u57 Z3034 57),Z4925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5014,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1056,(R Z5762 u109 109),Z1056,Z1056⟩,(R Z2183 u122 122),(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z319 71),(R Z5154 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R Z5865 u63 63) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u62 Z2362 62),Z3619⟩,⟨⟨(R u76 Z523 76),Z5304,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1704 65),(R Z7021 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u52 Z2619 52),Z3873⟩,⟨⟨(R u71 Z733 71),Z5668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1894,(R (R Z7741 u28 28) u99 99),Z1894,Z1894⟩,Z2825,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5048,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1114 82),(R (R Z5785 u63 63) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,Z2234,Z3337⟩,⟨⟨(R u7 Z339 7),(R Z5180 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1424 90),(R Z6495 u28 28),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2408,Z3692⟩,⟨⟨(R u76 Z587 76),Z5478,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1746,(R Z7253 u28 28),Z1746,Z1746⟩,(R u52 Z2671 52),(R Z4122 u84 84)⟩,⟨⟨(R Z783 u12 12),Z5699,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1955,Z2878,Z4681⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5096 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5816 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2259,Z3412⟩,⟨⟨(R u1 Z402 1),(R (R Z5246 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1558,(R Z6783 u28 28),Z1558,Z1558⟩,Z2481,Z3738⟩,⟨⟨(R u93 Z631 93),(R (R Z5607 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1764,Z7441,Z1764,Z1764⟩,Z2719,Z4246⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5722,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u7 Z1995 7),(R u57 Z2948 57),(R Z4908 u84 84)⟩⟩,⟨⟨⟨Z269,(R Z5133 u84 84),Z269,Z269⟩,⟨Z1207,Z5845,Z1207,Z1207⟩,(R u76 Z2284 76),Z3469⟩,⟨⟨(R u90 Z476 90),(R (R Z5276 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1638,(R Z6844 u28 28),Z1638,Z1638⟩,(R u121 Z2538 121),Z3805⟩,⟨⟨Z685,Z5644,Z685,Z685⟩,⟨(R u40 Z1831 40),(R Z7594 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u62 Z2783 62),Z4498⟩,⟨⟨Z940,Z5741,Z940,Z940⟩,(R u57 Z2095 57),(R u121 Z3058 121),Z4979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5019,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u69 69),Z5769,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R Z2188 u122 122),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z327 71),(R Z5161 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,Z5869,Z1374,Z1374⟩,(R u62 Z2368 62),Z3642⟩,⟨⟨Z532,(R (R Z5309 u63 63) u127 127),Z532,Z532⟩,⟨Z1724,(R Z7121 u99 99),Z1724,Z1724⟩,Z2652,Z3877⟩,⟨⟨(R u71 Z742 71),Z5676,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R Z7750 u28 28) u99 99),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2852,Z4610⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5061 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1132 7),Z5796,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2239 u99 99),Z3355⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5184 u84 84),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z6724 u99 99),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,(R (R Z2448 u109 109) u127 127),Z3708⟩,⟨⟨(R u76 Z592 76),(R (R Z5493 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1752,Z7266,Z1752,Z1752⟩,(R u52 Z2675 52),(R Z4154 u84 84)⟩,⟨⟨(R u76 Z791 76),Z5703,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1971 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5116 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u71 Z1174 71),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2270,Z3422⟩,⟨⟨(R u65 Z424 65),Z5256,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 Z1582 93),(R Z6811 u99 99),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2490,Z3756⟩,⟨⟨Z653,(R (R Z5616 u63 63) u127 127),Z653,Z653⟩,⟨Z1790,(R Z7470 u99 99),Z1790,Z1790⟩,Z2744,Z4330⟩,⟨⟨(R u65 Z856 65),(R Z5726 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z2024 u99 99) u104 104),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4912 u84 84)⟩⟩,⟨⟨⟨Z288,(R (R (R Z5137 u63 63) u84 84) u127 127),Z288,Z288⟩,⟨Z1222,(R (R Z5851 u63 63) u127 127),Z1222,Z1222⟩,Z2289,Z3475⟩,⟨⟨(R u76 Z481 76),(R Z5286 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1652,(R Z6865 u99 99),Z1652,Z1652⟩,(R u121 Z2547 121),Z3824⟩,⟨⟨(R Z701 u94 94),(R (R Z5649 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u52 (R u40 Z1837 40) 52),Z7622,(R u52 (R u40 Z1837 40) 52),(R u52 (R u40 Z1837 40) 52)⟩,(R u62 Z2790 62),Z4514⟩,⟨⟨(R Z966 u84 84),Z5748,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u121 Z2119 121),Z3071,Z4991⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21876 ok21876)
