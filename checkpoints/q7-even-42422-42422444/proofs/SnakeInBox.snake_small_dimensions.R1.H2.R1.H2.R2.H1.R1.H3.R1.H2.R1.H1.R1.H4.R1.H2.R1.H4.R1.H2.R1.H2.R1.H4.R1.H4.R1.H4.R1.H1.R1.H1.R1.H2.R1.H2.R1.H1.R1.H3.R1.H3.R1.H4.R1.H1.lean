import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s37521 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 909828291207708714) (lf 90117)) (node (lf 11611185315) (lf 981902375571374166) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 8412724203990356328502) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967038111) (lf 792721503199559712) (lf 14967038111) (lf 14967038111))) (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 918834384642424872) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 8855491099955487916090) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781959) (lf 127555697967112) (lf 16577781959) (lf 16577781959))) (node (node (lf 1204243) (lf 123154362794024) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 1035951066443415592) (lf 101167016476820) (lf 101167016476820)) (node (lf 101553901350691461298454544) (lf 8634040106774604464200) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175145169) (lf 7305586274501646270484) (lf 16175145169) (lf 16175145169))) (node (node (lf 981871590588432522) (lf 1116994971498381370) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405487) (lf 8634103141776224976940) (lf 106115691405487) (lf 106115691405487)) (node (lf 999917328870719638) (lf 9150666041026793046100) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1827007) (lf 6494019610548032061466) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1204359) (lf 3506491) (lf 891817192172601406) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 1035947767908483083) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007083520195) (lf 7822284280641524072506) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709823778976) (lf 5460866824533992112136) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 918828891648401546) (lf 3457387) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819243183) (lf 1053944574500093992) (lf 12819243183) (lf 12819243183)) (node (lf 1495239061920104516) (lf 8043735284817523802176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1117020816129425608) (lf 6051198665889813790732) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5704425477) (lf 954857688331354156) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669463) (lf 8043600165833586163756) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178546321) (lf 8855464086054305038408) (lf 132505178546321) (lf 132505178546321)) (node (lf 1007715) (lf 891813891221798932) (lf 1007715) (lf 1007715))) (node (node (lf 6375612447) (lf 1116998270033264704) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 9150422830154240180278) (lf 175926223028256) (lf 175926223028256)) (node (lf 1549304248956272712) (lf 9150639020528540401750) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3260681) (lf 6493992592248802672672) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 1044943978355015748) (lf 4630618117)) (node (lf 58827831877675) (lf 1080987065200279648) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 8043699252721969889338) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1044917586049024008) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 3375481) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 963880277192015912) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121509793800333) (lf 8412724209487914467392) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177963) (lf 6272586616372495335436) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429642899) (lf 954863185621057590) (lf 14429642899) (lf 14429642899)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (node (lf 14698602707) (lf 8634058123372137234508) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 7305658333195195957270) (lf 2023543) (lf 2023543))) (node (node (lf 14966841503) (lf 1053952273296474184) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 8412616117599299239990) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867162) (lf 8634103170363527299168) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3391829) (lf 319495) (lf 319495)) (node (lf 8633913990596238000266) (lf 1117021359777448042) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044949476249747652) (lf 9150548933142830039098) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 56631493189671) (lf 1044925282630533128) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 3288473609) (lf 9060024331) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 1008922871206674472) (lf 3959840787) (lf 3959840787)) (node (lf 14027448519) (lf 8486421118188385828936) (lf 14027448519) (lf 14027448519)) (node (lf 1974479) (lf 828755799320117260) (lf 1974479) (lf 1974479))) (node (node (lf 87970997764232) (lf 1116992772206690358) (lf 87970997764232) (lf 87970997764232)) (node (lf 102816351084699) (lf 8265096202707324796972) (lf 102816351084699) (lf 102816351084699)) (node (lf 990909030104334484) (lf 8855401042256591503444) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577650871) (lf 1044943975268007958) (lf 16577650871) (lf 16577650871))) (node (node (lf 2886000675) (lf 963886877550231636) (lf 2886000675) (lf 2886000675)) (node (lf 46734412128261) (lf 8634031089679745056822) (lf 46734412128261) (lf 46734412128261)) (node (lf 12913153249393756520478) (lf 792708309060026376) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3244321) (lf 7305703377987562766374) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 891813893100847152) (lf 155659)) (node (lf 15369347237) (lf 1026938372113596502) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338081) (lf 127554489901094) (lf 6510338081) (lf 6510338081))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 1008906378532012072) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 120410416439491) (lf 7822320312737077985344) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076843046387410583718) (lf 8191237149027105013768) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10134659219) (lf 128652189450280) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680295) (lf 1035953265466703912) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 8412697192288196706376) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 7010456383720266088468) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214813717) (lf 954868683179196480) (lf 2214813717) (lf 2214813717)) (node (lf 12953575607) (lf 8855491092258906521644) (lf 12953575607) (lf 12953575607)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227907) (lf 1044931880908357658) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3277119) (lf 909834889216999492) (lf 1335435)) (node (lf 1035923583015338118) (lf 1080983766396960858) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023044291) (lf 8855301948771138011194) (lf 127008023044291) (lf 127008023044291)) (node (lf 7181492323) (lf 1044912088490803208) (lf 7181492323) (lf 7181492323))) (node (node (lf 253963) (lf 3375473) (lf 253963) (lf 253963)) (node (lf 1433771) (lf 918839882200645672) (lf 1433771) (lf 1433771)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 828743704692031500) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14295408787) (lf 1008900883591462956) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322647) (lf 8855256905078282829868) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855378520966094717072) (lf 9150620998433449492552) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 8191246162823429537812) (lf 811059) (lf 811059))) (node (node (lf 4228112407) (lf 954873081225707592) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 7896071254737473241142) (lf 106115691389089) (lf 106115691389089)) (node (lf 12765696389844703002698) (lf 8855446081551400173658) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 1044926383752790048) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3162443) (lf 1044946177512521798) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1035953267949748324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 7896161328929044070458) (lf 4899512329) (lf 4899512329)) (node (lf 1603345245796859940) (lf 6051252706886319079432) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 1433735) (lf 3473785) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1035937872303685672) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707800064226900869260) (lf 8634103152771341254720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177957) (lf 7674539165976971395084) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551422750854) (lf 981884783385329718) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711688377) (lf 7822320301741961707564) (lf 16711688377) (lf 16711688377)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7305703369191469744150) (lf 7986798679) (lf 7986798679))) (node (node (lf 6510092321) (lf 1117002668079775816) (lf 6510092321) (lf 6510092321)) (node (lf 13624729795) (lf 9150485880549023481910) (lf 13624729795) (lf 13624729795)) (node (lf 15101305051) (lf 9150621011627589025888) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 1044928583044513828) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3178841) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 837764092583575592) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249747592) (lf 8634058113476532584506) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13208400238163494748198) (lf 7305658325498614562824) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5436219409) (lf 123154362793995) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1117009263874179112) (lf 1466515) (lf 1466515)) (node (lf 14966972619) (lf 7896161336625625464904) (lf 14966972619) (lf 14966972619)) (node (lf 1925295) (lf 828759097855049740) (lf 1925295) (lf 1925295))) (node (node (lf 101165808386184) (lf 900822189384204346) (lf 101165808386184) (lf 101165808386184)) (node (lf 102816283967642) (lf 9150539918246993887276) (lf 102816283967642) (lf 102816283967642)) (node (lf 6376054855) (lf 8855419056655101018196) (lf 6376054855) (lf 6376054855)) (node (lf 136905708339384) (lf 6493974574551758274586) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15235063971) (lf 1008922873824018516) (lf 15235063971) (lf 15235063971)) (node (lf 125907571876035) (lf 8265105215404137693238) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025195735) (lf 666609718919331852) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 936849888703545382) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 7305793455477668479024) (lf 548883)) (node (lf 1368103) (lf 1080981567373705302) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 9150611981338590085174) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 855780694075883568) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 3020038157) (lf 3359079) (lf 3020038157) (lf 3020038157)) (node (lf 3288719403) (lf 1080963973643681832) (lf 3288719403) (lf 3288719403)) (node (lf 8634058124478226456714) (lf 8412616123096857378880) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132506789404873) (lf 8191246156226359771144) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403111059) (lf 136348770959400) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1080992560946429992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085556937) (lf 9150566955237920948296) (lf 123709085556937) (lf 123709085556937)) (node (lf 974965) (lf 6493974571253223391252) (lf 974965) (lf 974965))) (node (node (lf 156132798840852) (lf 1008911878707740736) (lf 156132798840852) (lf 156132798840852)) (node (lf 12819325103) (lf 7379535399074901999670) (lf 12819325103) (lf 12819325103)) (node (lf 6510272585) (lf 8855446079352376918102) (lf 6510272585) (lf 6510272585)) (node (lf 3350935) (lf 936849887898239002) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597603) (lf 3408193) (lf 127556637884486) (lf 1597603)) (node (lf 26940786663461) (lf 1117012563684425818) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486466154191170060422) (lf 7896107285733515526202) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369789635) (lf 8191020976244990836744) (lf 15369789635) (lf 15369789635))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 8634040102376557953088) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355992207350703931434) (lf 7453151215494289850380) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14295408773) (lf 1116987274648551468) (lf 14295408773) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7822257251347178405932) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 8043735291414593568844) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 6051225692985136201750) (lf 2023603) (lf 2023603))) (node (node (lf 10805829783) (lf 981894679258415176) (lf 10805829783) (lf 10805829783)) (node (lf 106115624272048) (lf 8486367065097252634678) (lf 106115624272048) (lf 106115624272048)) (node (lf 104576584825607806998102042) (lf 9150612001129799385178) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244303) (lf 909828290536620064) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 1044949476315889738) (lf 11074117765)) (node (lf 129204227498147) (lf 1053968763756265483) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 8634031091878768312378) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307766132901) (lf 7231844327605877866504) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1695919) (lf 3375485) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 954875276826345512) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1695823) (lf 8855491103254022799424) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 828750301761896460) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805764233) (lf 1026920779659116598) (lf 10805764233) (lf 10805764233)) (node (lf 32439015923739) (lf 8412616112101741101100) (lf 32439015923739) (lf 32439015923739)) (node (lf 5704933397) (lf 8855473095452583051340) (lf 5704933397) (lf 5704933397)) (node (lf 16712130791) (lf 936849887629803542) (lf 16712130791) (lf 16712130791))) (node (node (lf 12953329809) (lf 1008918475777507404) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 8412634131997808754742) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 8634112179761805312100) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 882806693040783396) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1351106279510458380) (lf 963864884028997672) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 58829174317131) (lf 8486511182484352008250) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 828759097586614280) (lf 16577798375) (lf 16577798375))) (node (node (lf 14026940557) (lf 102263909990440) (lf 14026940557) (lf 14026940557)) (node (lf 12550824099) (lf 1080981565829988392) (lf 12550824099) (lf 12550824099)) (node (lf 1827023) (lf 8486457146985404858440) (lf 1827023) (lf 1827023)) (node (lf 1974385) (lf 936849886958714892) (lf 1974385) (lf 1974385))) (node (node (lf 3959644179) (lf 963872583899070522) (lf 3959644179) (lf 3959644179)) (node (lf 35738356211759) (lf 8265123224305089069100) (lf 35738356211759) (lf 35738356211759)) (node (lf 65427317907527) (lf 8855446078252865290324) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007707) (lf 7453205266386399789082) (lf 1007707) (lf 1007707))) (node (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 117111747322053) (lf 8855401025763917086774) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025162911) (lf 127552745070604) (lf 123710025162911) (lf 123710025162911)) (node (lf 3457321) (lf 1044942876830105638) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1044943977012838448) (lf 1138821)) (node (lf 56628540203047) (lf 1008926172627337306) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 8855491097756464660534) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709958095056) (lf 127555160940592) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552868493) (lf 3539303) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 954865381221548072) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921925) (lf 9150485886046581620800) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1044957168468213768) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 14161240211) (lf 864785695783780396) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 7379517379178834346028) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085556881) (lf 8855446071655795523656) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007735) (lf 7305658332095684329492) (lf 1007735) (lf 1007735))) (node (node (lf 1302559) (lf 1035933476740448320) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 8264979114614571089974) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 8120967253) (lf 9150611998930776129622) (lf 8120967253) (lf 8120967253)) (node (lf 3383707) (lf 7674755346455666966554) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7305793463174249873470) (lf 1409359877)) (node (lf 1333091880732508196) (lf 1035951068926492768) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120453701) (lf 8486403096093294919738) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007331) (lf 6493929528659879837704) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187975) (lf 3424627) (lf 1187975) (lf 1187975)) (node (lf 35737416572945) (lf 1080969471201902632) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306155323589) (lf 8412697187890150195264) (lf 130306155323589) (lf 130306155323589)) (node (lf 15772442795) (lf 5682272791614206427148) (lf 15772442795) (lf 15772442795))) (node (node (lf 10256777044239291965446) (lf 864791193341919286) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1515703) (lf 9150422824656682041388) (lf 1515703) (lf 1515703)) (node (lf 14430150867) (lf 8634040108973627719756) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 8191075027137100775446) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12819095707) (lf 1026930675263766600) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 7822320307239519846454) (lf 1597507) (lf 1597507)) (node (lf 122610245066907) (lf 8855491117547673960538) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 7305793446681575456800) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3211601) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 1117019160485757030) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107132035269) (lf 8265105217603160948794) (lf 128107132035269) (lf 128107132035269)) (node (lf 1044961022799544484) (lf 6272631650169745866760) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1053954470104891432) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5302214727) (lf 7896125307828606435400) (lf 5302214727) (lf 5302214727)) (node (lf 1974507) (lf 6272640659568023879692) (lf 1974507) (lf 1974507))) (node (node (lf 12416458901) (lf 1053942377423388726) (lf 12416458901) (lf 12416458901)) (node (lf 11585104749883086422042) (lf 7822338316140471222316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510330671253) (lf 8043744303011894837332) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023639) (lf 7305793441184017317910) (lf 2023639) (lf 2023639))) (node (node (lf 1008911880453079184) (lf 1080976069815566412) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412161093) (lf 7896161326730020814902) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332690034775) (lf 9150666049822886068324) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 1044949473765752868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490069641) (lf 3277151) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1053936877918584872) (lf 97318390292621) (lf 97318390292621)) (node (lf 99739700883462732043010058) (lf 8634103149472806371386) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608413863) (lf 1044931879700398088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 116557561364520) (lf 11879587985) (lf 11879587985)) (node (lf 12013838485) (lf 1035947767908483112) (lf 12013838485) (lf 12013838485)) (node (lf 62127843418185) (lf 8043744296414825070664) (lf 62127843418185) (lf 62127843418185)) (node (lf 202317723467824) (lf 1044942875085275148) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 120407194820755) (lf 1035930175722176523) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417495893935505438) (lf 8855419034664868462636) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135804653068487) (lf 8634112170965712289876) (lf 135804653068487) (lf 135804653068487)) (node (lf 1933532) (lf 6272640667264605274138) (lf 1933532) (lf 1933532))) (node (node (lf 55528357437477) (lf 1080980467862077524) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853765) (lf 8486484158687564480566) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610245099679) (lf 765696606900404250) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244331) (lf 1044949473899970598) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 936849888971980842) (lf 155653)) (node (lf 125905692565667) (lf 981902375839809622) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 8486511180285328752694) (lf 125908377182341) (lf 125908377182341)) (node (lf 8265145767599913156766) (lf 127554087198752) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 954863182198259752) (lf 130303739076749) (lf 130303739076749)) (node (lf 120410282221763) (lf 9150639005135377612858) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781927) (lf 7305793433487435923464) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 123154631229480) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 1053965465221333032) (lf 11946721428) (lf 11946721428)) (node (lf 101553901350691461164236816) (lf 8855401035659521736776) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175145137) (lf 6125012668180596998164) (lf 16175145137) (lf 16175145137))) (node (node (lf 981886983952621706) (lf 900825487650652224) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115691405471) (lf 9150611975841031946284) (lf 106115691405471) (lf 106115691405471)) (node (lf 1108007568553951382) (lf 8265123247394833252438) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510599358) (lf 828755800259641370) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1335431) (lf 3522875) (lf 936853188446388286) (lf 1335431)) (node (lf 127005875298467) (lf 1035947770391609434) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393167559) (lf 8043645209526441345082) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859683) (lf 7231754255613330292744) (lf 1859683) (lf 1859683))) (node (node (lf 918828891447050372) (lf 3506539) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450159) (lf 1080966172666970152) (lf 1450159) (lf 1450159)) (node (lf 1495239061920104460) (lf 8265096213702441074752) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1117024664621465800) (lf 6124985642184786214924) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1243039678052057092) (lf 963864887317676076) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015642841239) (lf 8264961094718503436332) (lf 105015642841239) (lf 105015642841239)) (node (lf 132506252353681) (lf 9150611991234194735176) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007699) (lf 936849887495585812) (lf 1007699) (lf 1007699))) (node (node (lf 2080595991) (lf 918844280247222279) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 7379562420672666271798) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 9150666042126304673878) (lf 1794139) (lf 1794139)) (node (lf 3293449) (lf 1044925284241145888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 1044946177378304068) (lf 4630683653)) (node (lf 58827831894059) (lf 1117015861950873696) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899528713) (lf 8633995063081749282874) (lf 4899528713) (lf 4899528713)) (node (lf 1603345245797105732) (lf 828747002958528520) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1433739) (lf 3408249) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 981894675969933352) (lf 106114751783085) (lf 106114751783085)) (node (lf 130305886822541) (lf 8486511185782886891584) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726117) (lf 828747003226963980) (lf 15906726117) (lf 15906726117))) (node (node (lf 12282224791) (lf 954863185889493046) (lf 12282224791) (lf 12282224791)) (node (lf 1581241) (lf 8633941012189639344172) (lf 1581241) (lf 1581241)) (node (lf 14430134467) (lf 8855419052257054507084) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 828755799991205910) (lf 8121147495) (lf 8121147495))) (node (node (lf 1318945) (lf 1080973870792310856) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 8486403093894271664182) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253801626) (lf 9150612004428334268512) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293463) (lf 7305658340891777351716) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3424597) (lf 581639) (lf 581639)) (node (lf 8633913991695749628042) (lf 1117024658043895920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 936859236700815496) (lf 8265123232001670463546) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 65427854647335) (lf 6494001586253917896712) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 5435957257) (lf 100064886702087) (lf 5435957257) (lf 5435957257)) (node (lf 1499315) (lf 1026937269984591912) (lf 1499315) (lf 1499315)) (node (lf 14966989007) (lf 8633995070778330677320) (lf 14966989007) (lf 14966989007)) (node (lf 1974447) (lf 7231889365801174908940) (lf 1974447) (lf 1974447))) (node (node (lf 101165808402580) (lf 1116992772475125814) (lf 101165808402580) (lf 101165808402580)) (node (lf 104466155454634) (lf 8486457131592242069548) (lf 104466155454634) (lf 104466155454634)) (node (lf 120960574849172) (lf 9150548947436481200212) (lf 120960574849172) (lf 120960574849172)) (node (lf 2039929) (lf 1044946174291296278) (lf 2039929) (lf 2039929))) (node (node (lf 11208532131) (lf 963886877818667092) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 8855392018564662329398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12913153249393756454942) (lf 792708309462679560) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277089) (lf 7453277330577507614758) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 936849889374634032) (lf 286731)) (node (lf 125905692565637) (lf 1035945571099918422) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 8486529194683838267446) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 53332689952801) (lf 101166479269930) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 1026920777309929512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129207314768067) (lf 7896107289032050409536) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404901) (lf 1044942874816839688) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 131950455947304) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1053967664244621352) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709085573321) (lf 8486484168583169130568) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 7231817312605183361044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214813709) (lf 954868683447631936) (lf 2214813709) (lf 2214813709)) (node (lf 12953575599) (lf 9150638997438796218412) (lf 12953575599) (lf 12953575599)) (node (lf 6510272597) (lf 9150566962934502342742) (lf 6510272597) (lf 6510272597)) (node (lf 3260675) (lf 855785094605422618) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3309887) (lf 936856486981271620) (lf 1597579)) (node (lf 1035927981061849222) (lf 1080983764853276683) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023109831) (lf 9150449853951027707962) (lf 127008023109831) (lf 127008023109831)) (node (lf 6913024067) (lf 7231790284410349322248) (lf 6913024067) (lf 6913024067))) (node (node (lf 385035) (lf 3408241) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 954868679756480552) (lf 12819226791) (lf 12819226791)) (node (lf 121510062301387) (lf 8043744292016778559552) (lf 121510062301387) (lf 121510062301387)) (node (lf 1630370142498865226) (lf 7010429357724455305228) (lf 1630370142498865226) (lf 1630370142498865226))) (node (node (lf 1220741) (lf 1008900883859898412) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 9150404810258172526636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966672) (lf 8855491107652069310536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 111830139851395718072385586) (lf 1044943975133790228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6375596055) (lf 954873081494143048) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 8043645207327418089526) (lf 106115691323553) (lf 106115691323553)) (node (lf 12765696389844703002650) (lf 9150593986731289870426) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 1044931881311010848) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3195211) (lf 8191291226307494019142) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 1080989264223535204) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416009) (lf 8043735281518988918842) (lf 5436416009) (lf 5436416009)) (node (lf 128108474425509) (lf 6125039683181291503624) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1695879) (lf 3539321) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1053952271081603112) (lf 132504104607917) (lf 132504104607917)) (node (lf 8707854109071898132620) (lf 9150611986836148224064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177933) (lf 6125039685380314759180) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805764245) (lf 981884783653765174) (lf 10805764245) (lf 10805764245)) (node (lf 1531963) (lf 7896107278036934131756) (lf 1531963) (lf 1531963)) (node (lf 8043744303020015894674) (lf 8634103159368411021388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 1044931880639922198) (lf 7986798647) (lf 7986798647))) (node (node (lf 10625756967207516225552) (lf 954875280248963148) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161600707) (lf 7822338321638029361206) (lf 14161600707) (lf 14161600707)) (node (lf 14832853205) (lf 8855491120846208843872) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 828759099465662500) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044949476249731208) (lf 8855419042361449857082) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1612353544697462822) (lf 7674593206973476683784) (lf 1612353544697462822) (lf 1612353544697462822))) (node (node (lf 9731940489) (lf 126452897726475) (lf 9731940489) (lf 9731940489)) (node (lf 12550856883) (lf 981902372551442472) (lf 12550856883) (lf 12550856883)) (node (lf 1695947) (lf 8043735289215570313288) (lf 1695947) (lf 1695947)) (node (lf 1892559) (lf 7453277316283856453644) (lf 1892559) (lf 1892559))) (node (node (lf 1269787) (lf 918836587893719098) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 8265105209906579554348) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6376054807) (lf 9150566961834990714964) (lf 6376054807) (lf 6376054807)) (node (lf 16712122552) (lf 828750302701420570) (lf 16712122552) (lf 16712122552))) (node (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289283) (lf 8412679167994082541622) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195727) (lf 720652914045222924) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 127555698212902) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548899) (lf 3408183) (lf 1044942877501194288) (lf 548899)) (node (lf 30239724216359) (lf 1080981567642140758) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687899719) (lf 8634112154473037873206) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212065) (lf 891809491497566256) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 5167751181) (lf 3408231) (lf 5167751181) (lf 5167751181)) (node (lf 3288719399) (lf 1116992771199516712) (lf 3288719399) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 8486403099391829803072) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835915977) (lf 1044943974328483848) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12013723795) (lf 819749699241558060) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1117021358502264872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 132505178579145) (lf 8412724213885960978504) (lf 132505178579145) (lf 132505178579145)) (node (lf 958563) (lf 828750302298767380) (lf 958563) (lf 958563))) (node (node (lf 156132798840844) (lf 1008911878976176192) (lf 156132798840844) (lf 156132798840844)) (node (lf 12819325087) (lf 7822257256844736544822) (lf 12819325087) (lf 12819325087)) (node (lf 8120967255) (lf 9150593984532266614870) (lf 8120967255) (lf 8120967255)) (node (lf 3449251) (lf 127555698114586) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 936859785516154954) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1026943869403299936) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489772093574) (lf 8043681238323460374586) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15369789603) (lf 1044916486537379848) (lf 15369789603) (lf 15369789603))) (node (node (lf 647215) (lf 3539313) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 112713566560397) (lf 8855401031261475225664) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 7674512144379207122956) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 1116987274916986924) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8043618180232095678508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839167571) (lf 8634031101774372962380) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 828747003898052630) (lf 1859795) (lf 1859795))) (node (node (lf 12819112095) (lf 1008916276754251848) (lf 12819112095) (lf 12819112095)) (node (lf 106115624272032) (lf 8633941017687197483062) (lf 106115624272032) (lf 106115624272032)) (node (lf 122610379350219) (lf 8634112174264247173210) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260687) (lf 936849888300892192) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 129205167038635) (lf 1053968765970890854) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 8855392020763685584954) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474179749) (lf 7305631303900850290696) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7600842271574581133446) (lf 3391869) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 981896874993221672) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5436465227) (lf 9150639008433912496192) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 7010483400919983849484) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458903) (lf 1026920779927552054) (lf 12416458903) (lf 12416458903)) (node (lf 11585104751532957909034) (lf 8486403088396713525292) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 5704818709) (lf 9150621000632472748108) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 999900282413105174) (lf 16712130775) (lf 16712130775))) (node (node (lf 15100813457) (lf 1026932874555457612) (lf 15100813457) (lf 15100813457)) (node (lf 8338874188302428700867) (lf 8633995060882726027318) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14832804045) (lf 9150621013826612281444) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 127555698196516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3473755) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351104630041640972) (lf 981879282806915112) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50032947060803) (lf 8634085135074296856634) (lf 50032947060803) (lf 50032947060803)) (node (lf 15638257863) (lf 7231916385199915925512) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805715081) (lf 109960223064104) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1117010363385823272) (lf 12550824083) (lf 12550824083)) (node (lf 1712209) (lf 8634031099575349706824) (lf 1712209) (lf 1712209)) (node (lf 24696987728) (lf 127555697999884) (lf 24696987728) (lf 24696987728))) (node (node (lf 6107389979) (lf 981886982677020730) (lf 6107389979) (lf 6107389979)) (node (lf 34638576148527) (lf 8412697176895033917484) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232641372183) (lf 9150593983432754987092) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 6125057707475405668378) (lf 1007675) (lf 1007675))) (node (node (lf 15235113123) (lf 1035944469373550603) (lf 15235113123) (lf 15235113123)) (node (lf 125907840344261) (lf 9150548930943806783542) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321423) (lf 127553281941524) (lf 15101321423) (lf 15101321423)) (node (lf 3522857) (lf 7453376409769309945894) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1044946176036126768) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1026940570868416602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 9150639002936354357302) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709958095008) (lf 127555160989744) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 774698310208405636) (lf 3359083) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 963872580610506792) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921869) (lf 8633995066380284166208) (lf 44535388921869) (lf 44535388921869)) (node (lf 9150666052579048063176) (lf 5534689831825006821388) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 900814492534374444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 7527091331768779194412) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579089) (lf 9150593976835685220424) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 1044926382947483668) (lf 974947) (lf 974947))) (node (node (lf 2214846491) (lf 1053947875249963072) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 8486340043499488362550) (lf 1581121) (lf 1581121)) (node (lf 8120868937) (lf 8855473100950141190230) (lf 8120868937) (lf 8120868937)) (node (lf 3178761) (lf 1044946174559731738) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1044943977952362558) (lf 2483101701)) (node (lf 1333091880732491784) (lf 1053965467167572064) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 4899528773) (lf 8633977048683239768122) (lf 4899528773) (lf 4899528773)) (node (lf 15772442819) (lf 7231799291609604079624) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302673) (lf 3473779) (lf 1302673) (lf 1302673)) (node (lf 62126769446953) (lf 1116998268757737512) (lf 62126769446953) (lf 62126769446953)) (node (lf 114912724033677) (lf 8486484164185122619456) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 7305586270103599759372) (lf 15772246187) (lf 15772246187))) (node (node (lf 84023517546408279781031942) (lf 900819990092513334) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711622839) (lf 7379562415175108132908) (lf 16711622839) (lf 16711622839)) (node (lf 14698586323) (lf 8855401037858544992332) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 6493992586751244533782) (lf 991349) (lf 991349))) (node (node (lf 14966579355) (lf 1026930675532202056) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 7896107283534492270646) (lf 4765294659) (lf 4765294659)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326229) (lf 1044942876427452448) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 1117019159478976523) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 8412679170193105797178) (lf 114912455598217) (lf 114912455598217)) (node (lf 1062975421309026468) (lf 828752500516749320) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1080976068271767592) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 8043699260418551283784) (lf 6375989323) (lf 6375989323)) (node (lf 1974503) (lf 6494001588452941152268) (lf 1974503) (lf 1974503))) (node (node (lf 12416360585) (lf 1053942377691824182) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276715) (lf 9150503889449974857772) (lf 105015911276715) (lf 105015911276715)) (node (lf 120960574963908) (lf 8265105231896812109908) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023607) (lf 1044942875756363798) (lf 2023607) (lf 2023607))) (node (node (lf 1335331) (lf 1080976070084001868) (lf 1335331) (lf 1335331)) (node (lf 55530505183301) (lf 8265096208204882935862) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232909938767) (lf 9150639029324633423974) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522845) (lf 1044957170347261988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 900799099506311300) (lf 3318163) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1116987273641295912) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 9150611983537613340730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15504007367) (lf 882806691161735176) (lf 15504007367) (lf 15504007367))) (node (node (lf 14027071633) (lf 117656804573224) (lf 14027071633) (lf 14027071633)) (node (lf 12416491669) (lf 1053962166686400552) (lf 12416491669) (lf 12416491669)) (node (lf 62128917192781) (lf 8265105225299742343240) (lf 62128917192781) (lf 62128917192781)) (node (lf 202317723467824) (lf 7674737324360576057356) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 120409073901723) (lf 1053944576715079738) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893667069982) (lf 9150566939844758159404) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122609976533143) (lf 9150621005030519259220) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023647) (lf 6494001596149522546714) (lf 2023647) (lf 2023647))) (node (node (lf 10773096719422698307588) (lf 1080980468130512980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125907571875973) (lf 8634058111277509328950) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967070927) (lf 101165405528090) (lf 14967070927) (lf 14967070927)) (node (lf 3260715) (lf 1044957170481479718) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 127555698245674) (lf 286725)) (node (lf 15369281699) (lf 1008923973335646294) (lf 15369281699) (lf 15369281699)) (node (lf 8412670172896167502018) (lf 8634085132875273601078) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1843297) (lf 792724801734443046) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 963870381587218472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206375243971) (lf 9150666026733141884986) (lf 129206375243971) (lf 129206375243971)) (node (lf 15503777959) (lf 7453367386077380771848) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812111379) (lf 125353654517800) (lf 1812111379) (lf 1812111379)) (node (lf 12349374612) (lf 1080987063388209192) (lf 12349374612) (lf 12349374612)) (node (lf 114912858317001) (lf 9150548940839411433544) (lf 114912858317001) (lf 114912858317001)) (node (lf 16174948529) (lf 6272586620770541846548) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983751221386) (lf 900825487919087680) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12953575611) (lf 8855473077860397006892) (lf 12953575611) (lf 12953575611)) (node (lf 1108003719927611542) (lf 8486484176279750525014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 1044928582373425178) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3162431) (lf 127556101013566) (lf 1597575)) (node (lf 127005875364007) (lf 1053962168901124186) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 8265006138411358617658) (lf 127008023060679) (lf 127008023060679)) (node (lf 6913040483) (lf 7305541231908302716936) (lf 6913040483) (lf 6913040483))) (node (node (lf 385041) (lf 3539307) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1116994970222805032) (lf 11745452199) (lf 11745452199)) (node (lf 1495237412451287052) (lf 8634031095177303195712) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1117024664621449416) (lf 6272559594774731063308) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220755) (lf 963864887586111532) (lf 1220755) (lf 1220755)) (node (lf 100617327796375) (lf 8486322023603420708908) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609906966728) (lf 8634112164368642523208) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1007667) (lf 1044942875622146068) (lf 1007667) (lf 1007667))) (node (node (lf 4228112411) (lf 918844280247222283) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 7527136373262611120182) (lf 175926222913568) (lf 175926222913568)) (node (lf 52232909840411) (lf 8486511200076538052698) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 6494001599448057430048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 1044949475913236548) (lf 4630814725)) (node (lf 58827831861283) (lf 1117015862219309152) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436416069) (lf 8855355991966666555450) (lf 5436416069) (lf 5436416069)) (node (lf 1603345245797105700) (lf 7305604282303086018568) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 1695883) (lf 3424633) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1008916274136809512) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854109071898132676) (lf 8634085138372831739968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7010456379322219577356) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429708439) (lf 963870384875814966) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 8855301941074556616748) (lf 16711688377) (lf 16711688377)) (node (lf 14430134419) (lf 9150566957436944203852) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 1044928582104989718) (lf 8121147479) (lf 8121147479))) (node (node (lf 4362346527) (lf 1080973871060746312) (lf 4362346527) (lf 4362346527)) (node (lf 14161584323) (lf 8633977046484216512566) (lf 14161584323) (lf 14161584323)) (node (lf 990912328639266970) (lf 8634112177562782056544) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326231) (lf 1044926384021225508) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3473749) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1117024658312331376) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 8412697184591615311930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1612353544697692230) (lf 828753600028393480) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 3288604689) (lf 102263909990407) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 1053958868151468072) (lf 1532083) (lf 1532083)) (node (lf 1712335) (lf 8855355999663247949896) (lf 1712335) (lf 1712335)) (node (lf 1925351) (lf 7453250294686092181516) (lf 1925351) (lf 1925351))) (node (node (lf 101165137297544) (lf 864793392365174842) (lf 101165137297544) (lf 101165137297544)) (node (lf 104466155454618) (lf 8634031084182186917932) (lf 104466155454618) (lf 104466155454618)) (node (lf 1761367) (lf 8486484175180238897236) (lf 1761367) (lf 1761367)) (node (lf 206716307161204) (lf 6125039693076896153626) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 11476967587) (lf 981901276059746388) (lf 11476967587) (lf 11476967587)) (node (lf 112713432342723) (lf 9150539923744552026166) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913153249393488019486) (lf 127552476635144) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195173) (lf 1044931881713664038) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 127555698294832) (lf 548875)) (node (lf 15369281669) (lf 1035945568885194763) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 8634103147273783115830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6510223393) (lf 101166881873968) (lf 6510223393) (lf 6510223393))) (node (node (lf 1663115) (lf 3506533) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 1035927976698888232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8043708269824413548682) (lf 8043681241621995257920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659657) (lf 7453376393276635529224) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013707411) (lf 131950724382760) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 1117018059967332392) (lf 65425170161703) (lf 65425170161703)) (node (lf 132505178595529) (lf 8634058121173113978952) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 6125039689778361270292) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812111373) (lf 963875882433953856) (lf 1812111373) (lf 1812111373)) (node (lf 12953575583) (lf 9150666019036560490540) (lf 12953575583) (lf 12953575583)) (node (lf 5839167561) (lf 8412724221582542372950) (lf 5839167561) (lf 5839167561)) (node (lf 3318163) (lf 891813891624452122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3350935) (lf 127556503666756) (lf 1335443)) (node (lf 1035927981531652230) (lf 1080983766665396314) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7896134315035445444742) (lf 7527172404258653405242) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15504023779) (lf 7305577260705321746440) (lf 15504023779) (lf 15504023779))) (node (node (lf 385031) (lf 3441009) (lf 385031) (lf 385031)) (node (lf 1433767) (lf 963875879145439272) (lf 1433767) (lf 1433767)) (node (lf 130306155323595) (lf 8265105220901695832128) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630370142498865194) (lf 7231790286609372577804) (lf 1630370142498865194) (lf 1630370142498865194))) (node (node (lf 14295408773) (lf 1035922479140667403) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 7084387488397454164012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906933904) (lf 9150639012831959007304) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023651) (lf 7674755343157132083220) (lf 2023651) (lf 2023651))) (node (node (lf 6375858207) (lf 963880280480464968) (lf 6375858207) (lf 6375858207)) (node (lf 106115288670369) (lf 8265006136212335362102) (lf 106115288670369) (lf 106115288670369)) (node (lf 12765696389844702937114) (lf 8486529214475047567450) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162383) (lf 855785095008075808) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 1044949476047454278) (lf 13221568645)) (node (lf 102816082665643) (lf 1117018060974129252) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614661) (lf 8265096210403906191418) (lf 114912455614661) (lf 114912455614661)) (node (lf 125909316706469) (lf 6493974564656153624584) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1080973869248479272) (lf 132503030833297) (lf 132503030833297)) (node (lf 8707854107422429315212) (lf 8855473088855513284672) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177901) (lf 6272613637970259607564) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659209) (lf 1008906381149601846) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 8043681230626878980140) (lf 34638576115755) (lf 34638576115755)) (node (lf 1744981) (lf 9150611993433217990732) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 855785094336987158) (lf 7986667575) (lf 7986667575))) (node (node (lf 12953329823) (lf 954875280517398604) (lf 12953329823) (lf 12953329823)) (node (lf 15235342531) (lf 7896125297933001785398) (lf 15235342531) (lf 15235342531)) (node (lf 14832853197) (lf 9150639026026098540640) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 7305703376888051138596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 900814488306286632) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 15638257891) (lf 1044926382142177288) (lf 15638257891) (lf 15638257891))) (node (node (lf 10805715085) (lf 94567060045864) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1008923970718318632) (lf 12282388643) (lf 12282388643)) (node (lf 14966972615) (lf 8265096218100487585864) (lf 14966972615) (lf 14966972615)) (node (lf 1892527) (lf 1044931879968833548) (lf 1892527) (lf 1892527))) (node (node (lf 3959676955) (lf 954865384644313146) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 5839052823) (lf 8412724220483030745172) (lf 5839052823) (lf 5839052823)) (node (lf 136905708339384) (lf 7010483408616565243930) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12013854883) (lf 1026937272333533268) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 8486466144289054965814) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321435) (lf 720652914447876108) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 7305793449980110340134) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 7674737344151785357360) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 1117010364392734806) (lf 56628003282983) (lf 56628003282983)) (node (lf 98530627489893313900199942) (lf 8855473083357955145782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025113761) (lf 936845487368699952) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 3424615) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 864793387331960872) (lf 4228259887) (lf 4228259887)) (node (lf 8634058124478159274122) (lf 8633977051981774651456) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 8191291192222633558024) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161207443) (lf 819749699509993516) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 114912724066449) (lf 8486511190180933402696) (lf 114912724066449) (lf 114912724066449)) (node (lf 958547) (lf 7010483405318030360596) (lf 958547) (lf 958547))) (node (node (lf 156132396138508) (lf 1026926277217255488) (lf 156132396138508) (lf 156132396138508)) (node (lf 12819292335) (lf 7896044233139708969014) (lf 12819292335) (lf 12819292335)) (node (lf 8120885321) (lf 8486529212276024311894) (lf 8120885321) (lf 8120885321)) (node (lf 3482023) (lf 1044942876024799258) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1089541) (lf 3473729) (lf 127557308973136) (lf 1089541)) (node (lf 26940786663433) (lf 1035951068658057312) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 8265042167208377647162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772475619) (lf 5903633718300100444168) (lf 15772475619) (lf 15772475619))) (node (node (lf 81605370723245044590002182) (lf 3359091) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62125695672361) (lf 1035933474257109032) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886871693) (lf 9150548936441364922432) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 8191020978444014092300) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632915856606773254) (lf 837769595309211702) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 8633913990591875072044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107603027) (lf 8855392030659290234956) (lf 6107603027) (lf 6107603027)) (node (lf 1859763) (lf 1044919786011836438) (lf 1859763) (lf 1859763))) (node (node (lf 14966595743) (lf 1008916274136809483) (lf 14966595743) (lf 14966595743)) (node (lf 106115624206496) (lf 9150449851752004452406) (lf 106115624206496) (lf 106115624206496)) (node (lf 122610379350171) (lf 8855473103149164445786) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293455) (lf 999900283084193824) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 102816082649251) (lf 1080990361923141643) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614601) (lf 9150539925943575281722) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070778040516) (lf 7674566185375712411656) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 1008918473160097832) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 5436465223) (lf 9150666030031676768320) (lf 5436465223) (lf 5436465223)) (node (lf 8855504637150434525356) (lf 7231844329804901122060) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416376969) (lf 1035927978913873974) (lf 12416376969) (lf 12416376969)) (node (lf 11585104751532957909018) (lf 8633977040986658373676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12544308434414017740820) (lf 9150639015030982262860) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712130743) (lf 127555698081814) (lf 16712130743) (lf 16712130743))) (node (node (lf 15101075617) (lf 1035940071326973963) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 8855355989767643299894) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329612) (lf 8855491123045232099428) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440925) (lf 7305766427282834440228) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1351106279510409228) (lf 1008900880973791272) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 58829040083011) (lf 8855446063959214129210) (lf 58829040083011) (lf 58829040083011)) (node (lf 15638257831) (lf 7305703361494888349704) (lf 15638257831) (lf 15638257831))) (node (node (lf 11879456905) (lf 109960491499560) (lf 11879456905) (lf 11879456905)) (node (lf 12416606373) (lf 1008926169741606952) (lf 12416606373) (lf 12416606373)) (node (lf 62128917192783) (lf 8855392028460266979400) (lf 62128917192783) (lf 62128917192783)) (node (lf 24696987696) (lf 7305793435686459179020) (lf 24696987696) (lf 24696987696))) (node (node (lf 85232590957989897410068490) (lf 1008908580441292858) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148511) (lf 8486484153190006341676) (lf 34638576148511) (lf 34638576148511)) (node (lf 122609976631495) (lf 8634103163766457532500) (lf 122609976631495) (lf 122609976631495)) (node (lf 25502367860) (lf 7010501423015074758682) (lf 25502367860) (lf 25502367860))) (node (node (lf 8338730055520019054755) (lf 1053958870097805396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713432342661) (lf 8265123229802647207990) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321375) (lf 792716006044074006) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 7674737338654227218470) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1044949474571059248) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1026940571136852058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113812943986883) (lf 9150666024534118629430) (lf 113812943986883) (lf 113812943986883)) (node (lf 1013431976714698912) (lf 15570763899) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918813498284261508) (lf 3391851) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 981886979388424232) (lf 11879702699) (lf 11879702699)) (node (lf 42336231399437) (lf 9150503900445091135552) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 5682263784414951669772) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 900814492802809900) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 7822239236948668891180) (lf 101717107859607) (lf 101717107859607)) (node (lf 132506252353737) (lf 8486529204579442917448) (lf 132506252353737) (lf 132506252353737)) (node (lf 974931) (lf 7305703368091958116372) (lf 974931) (lf 974931))) (node (node (lf 2214846487) (lf 1080969473014235200) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8633913996089433210934) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120967241) (lf 9150621006130030886998) (lf 8120967241) (lf 8120967241)) (node (lf 3211529) (lf 1044949473094664218) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 1400875) (lf 1053965467436007520) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8855337977568157040698) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 7305586267904576503816) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 918844280247222312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510062301325) (lf 8634058116775067467840) (lf 121510062301325) (lf 121510062301325)) (node (lf 129207851638955) (lf 1044917586317459468) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10671546515) (lf 900819990360948790) (lf 10671546515) (lf 10671546515)) (node (lf 12953526455) (lf 7822284272944942678060) (lf 12953526455) (lf 12953526455)) (node (lf 14295916739) (lf 9150548943038434689100) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 7305649325995941199894) (lf 958565) (lf 958565))) (node (node (lf 12819095703) (lf 1035937874518523976) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 8043681236124437119030) (lf 5033730115) (lf 5033730115)) (node (lf 120410684874907) (lf 9150666044325327929434) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162391) (lf 1044943975939096608) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3260753) (lf 73735) (lf 73735)) (node (lf 8633859947400709554314) (lf 1117019160754192486) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 8486466146488078221370) (lf 128106595131529) (lf 128106595131529)) (node (lf 1062977070777794724) (lf 7231862342004387381256) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5435957261) (lf 3539325) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 8265060189303468556360) (lf 6375989319) (lf 6375989319)) (node (lf 16175128783) (lf 7453232280287582666764) (lf 16175128783) (lf 16175128783))) (node (node (lf 12416458889) (lf 1080963975187660854) (lf 12416458889) (lf 12416458889)) (node (lf 105015911276699) (lf 7896161321232462676012) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960574963860) (lf 8412679184486756958292) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577781975) (lf 7453376400973216923670) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 1117004866834595916) (lf 2617548835) (lf 2617548835)) (node (lf 55531042054213) (lf 8412670160794827784246) (lf 55531042054213) (lf 55531042054213)) (node (lf 12913153249393756520526) (lf 9150666050922397696102) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178785) (lf 1044928583178731558) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1138699) (lf 3342687) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 864791188308672552) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291233317385788735498) (lf 8855473085556978401338) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007335) (lf 891813890416492552) (lf 15504007335) (lf 15504007335))) (node (node (lf 14027202705) (lf 117657073008680) (lf 14027202705) (lf 14027202705)) (node (lf 12349489316) (lf 1117012562409111592) (lf 12349489316) (lf 12349489316)) (node (lf 62128917192777) (lf 8412679177889687191624) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177961) (lf 1044943974596919308) (lf 16175177961) (lf 16175177961))) (node (node (lf 120409073868947) (lf 1080966174479351866) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 8634085127377715462188) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 135804116066455) (lf 8855491114249139077204) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023615) (lf 828753601236353050) (lf 2023615) (lf 2023615))) (node (node (lf 88255274378863047984037892) (lf 1117009264881107028) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 8855419040162426601526) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967070879) (lf 909811794976522266) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 7231916403891613597738) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 855785096081817648) (lf 548869)) (node (lf 11611185285) (lf 1008923973604081750) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 8855446061760190873654) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338129) (lf 792724802137096230) (lf 6510338129) (lf 6510338129))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 981884780365135912) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 129207314784459) (lf 7527172407557188288576) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 7674728314962298044424) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812127763) (lf 126450682626059) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 1117015860944044072) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 8265123239698251857992) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057856721) (lf 828747003763834900) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8043618172539877081226) (lf 918839886428602432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 9150620983040286703660) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108007568553853078) (lf 8634058128869695373398) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 828759098794573850) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204363) (lf 3244351) (lf 891820490707484740) (lf 1204363)) (node (lf 819750800901554310) (lf 1080983764853276679) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118211393151171) (lf 8633941019886220738618) (lf 118211393151171) (lf 118211393151171)) (node (lf 7181475939) (lf 7674476113383164837896) (lf 7181475939) (lf 7181475939))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 900825483422728232) (lf 12819226795) (lf 12819226795)) (node (lf 1495239061920055308) (lf 8855392024062220468288) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1925227) (lf 6493920523659648335884) (lf 1925227) (lf 1925227))) (node (node (lf 14295408787) (lf 981879286095626284) (lf 14295408787) (lf 14295408787)) (node (lf 105015642742935) (lf 8633895976193365557292) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 8855473093253559795784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 811091) (lf 7674737328758622568468) (lf 811091) (lf 811091))) (node (node (lf 6375596059) (lf 918844284475113544) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 7822284278442500816950) (lf 106115691389105) (lf 106115691389105)) (node (lf 50033349713947) (lf 8634085152666482901082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7305658338692754096160) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 1044957172494745668) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1035953265466703883) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 9150503897146556252218) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604253569890156580) (lf 7674539163777948139528) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1026930672914726952) (lf 132504104607919) (lf 132504104607919)) (node (lf 8117504253868195217548) (lf 9150593972437638709312) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 7231817308207136849932) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429905047) (lf 963870385144250422) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 9150449846254446313516) (lf 2039993) (lf 2039993)) (node (lf 14698569923) (lf 8634085144969901506636) (lf 14698569923) (lf 14698569923)) (node (lf 8121147447) (lf 828759098526138390) (lf 8121147447) (lf 8121147447))) (node (node (lf 4362346513) (lf 1117002667811340360) (lf 4362346513) (lf 4362346513)) (node (lf 15235326147) (lf 8855337975369133785142) (lf 15235326147) (lf 15235326147)) (node (lf 999919527894007962) (lf 8855473106447699329120) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 7305676355290286866468) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3490133) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 819749693805658152) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044945627757707400) (lf 8486484160886587736122) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1612353544697692198) (lf 7231871349203642138632) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 5436088337) (lf 116557561364487) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1080980466318344232) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 9150503904843137646664) (lf 13893198023) (lf 13893198023)) (node (lf 1925327) (lf 1044928581433901068) (lf 1925327) (lf 1925327))) (node (node (lf 101165808402568) (lf 900822189115768890) (lf 101165808402568) (lf 101165808402568)) (node (lf 104466155389082) (lf 8855392013067104190508) (lf 104466155389082) (lf 104466155389082)) (node (lf 5839151127) (lf 8634058127770183745620) (lf 5839151127) (lf 5839151127)) (node (lf 16712122600) (lf 6272613645666841002010) (lf 16712122600) (lf 16712122600))) (node (node (lf 12013838499) (lf 981901276328181844) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853827) (lf 8043744286519220420662) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913148743045081579550) (lf 666609718516678668) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162407) (lf 891813892429758502) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 1044939578966261808) (lf 286739)) (node (lf 1026915284114751620) (lf 1053959969877868630) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167501956) (lf 8855464076158700388406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401457250336) (lf 101166881923120) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1155085) (lf 3539301) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1053942375476805672) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 7674737322161552801800) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161191059) (lf 136348502523944) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1117019159478976552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 132506252353743) (lf 8855419050058031251528) (lf 132506252353743) (lf 132506252353743)) (node (lf 1085497268139327664) (lf 6272613642368306118676) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214764557) (lf 981890281211904064) (lf 2214764557) (lf 2214764557)) (node (lf 12819325111) (lf 7084387493895012302902) (lf 12819325111) (lf 12819325111)) (node (lf 8120885333) (lf 8634085150467459645526) (lf 8120885333) (lf 8120885333)) (node (lf 3326211) (lf 909828290133966874) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3375425) (lf 936857586492899398) (lf 1597587)) (node (lf 8486322024707295297670) (lf 1117012563415990362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 7822320309438543102010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15772459235) (lf 7674512142180183867400) (lf 15772459235) (lf 15772459235))) (node (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055)) (node (lf 1564847) (lf 981890277923356712) (lf 1564847) (lf 1564847)) (node (lf 121509793849541) (lf 8412679173491640680512) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630370142498668586) (lf 7305577262904345001996) (lf 1630370142498668586) (lf 1630370142498668586))) (node (node (lf 1745045) (lf 1080958477897957420) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925142) (lf 7379535393577343860780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609772716176) (lf 9150666034429723279432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023635) (lf 5903651740395191353366) (lf 2023635) (lf 2023635))) (node (node (lf 10805829787) (lf 981894678989979720) (lf 10805829787) (lf 10805829787)) (node (lf 869299194036617376) (lf 8412580088802280210486) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12765696388194831515674) (lf 8634103167064992415834) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211535) (lf 891813892027105312) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 1044957172628963398) (lf 10000375941)) (node (lf 102815948431523) (lf 1117018061242564708) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 8486457139288823463994) (lf 128106595147973) (lf 128106595147973)) (node (lf 130307766132933) (lf 828750301493461000) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695903) (lf 3219847) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 1117002666804314152) (lf 132504104607889) (lf 132504104607889)) (node (lf 8707854109071898083468) (lf 9150620994035402981440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 6493974566855176880140) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416376981) (lf 1008906381418037302) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 8265042159511796252716) (lf 34638576050203) (lf 34638576050203)) (node (lf 5704933445) (lf 8634112166567665778764) (lf 5704933445) (lf 5704933445)) (node (lf 2040055) (lf 891813891356016662) (lf 2040055) (lf 2040055))) (node (node (lf 15100813471) (lf 981896878281670732) (lf 15100813471) (lf 15100813471)) (node (lf 14161633475) (lf 8265060179407863906358) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 9150666047623862812768) (lf 15101305045) (lf 15101305045)) (node (lf 3326235) (lf 1044931881579446308) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351106279510458404) (lf 954857684640038952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 50033081294923) (lf 8412724206189379584058) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608643271) (lf 7305676339897124077576) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 11879456909) (lf 100059182333963) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1026938369496236072) (lf 12282388627) (lf 12282388627)) (node (lf 1695943) (lf 8412670170690432434248) (lf 1695943) (lf 1695943)) (node (lf 1080992568866095278) (lf 855785093665898508) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 6107160603) (lf 954865384912748602) (lf 6107160603) (lf 6107160603)) (node (lf 35738356244535) (lf 9150548925446248644652) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232641470535) (lf 8634085149367948017748) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007723) (lf 7231844337501482516506) (lf 1007723) (lf 1007723))) (node (node (lf 15235080355) (lf 1026937272601968724) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 8634040096878999814198) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321431) (lf 792710508485935116) (lf 15101321431) (lf 15101321431)) (node (lf 3408169) (lf 7453367402570055188518) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 8191246178216592326704) (lf 1106053)) (node (lf 56628540153895) (lf 1117010364661170262) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 9150620988537844842550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709890896033) (lf 999895882152001584) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95117487743109) (lf 3457383) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 900822184887795752) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 132506789388489) (lf 1044949471886704648) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12013756563) (lf 837764098019508268) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 6863008545114027376684) (lf 101717107957911) (lf 101717107957911)) (node (lf 132506252353741) (lf 8634085142770878251080) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 7231844334202947633172) (lf 958515) (lf 958515))) (node (node (lf 156132798791692) (lf 1035933474257109003) (lf 156132798791692) (lf 156132798791692)) (node (lf 12819292319) (lf 8043618185729653817398) (lf 12819292319) (lf 12819292319)) (node (lf 6510256201) (lf 8634103164865969160278) (lf 6510256201) (lf 6510256201)) (node (lf 3547567) (lf 1044943975536443418) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3522881) (lf 127558248497246) (lf 872488965)) (node (lf 26940786647049) (lf 1035951066443415563) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 8412616119798322495546) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 3391859) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1053947873035026472) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510062301381) (lf 8265123235300205346880) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772442827) (lf 1044916486805815308) (lf 15772442827) (lf 15772442827))) (node (node (lf 10256777031044682629126) (lf 837769595577647158) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 8855274919476792344620) (lf 12953526455) (lf 12953526455)) (node (lf 6107619411) (lf 9150539935839179931724) (lf 6107619411) (lf 6107619411)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 10671579287) (lf 1008916277022687304) (lf 10671579287) (lf 10671579287)) (node (lf 106115221553312) (lf 7527172402059630149686) (lf 106115221553312) (lf 106115221553312)) (node (lf 121510733373595) (lf 9150621008329054142554) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 127555698163744) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 129205167055019) (lf 1080990363735162982) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 8043744288718243676218) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062977070778040484) (lf 1044923083607244808) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1026932871938015272) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6376005711) (lf 7822338331533634011208) (lf 6376005711) (lf 6376005711)) (node (lf 16175161575) (lf 1044925282898968588) (lf 16175161575) (lf 16175161575))) (node (node (lf 10805747849) (lf 1035927979182309430) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957843482) (lf 9150485875051465343020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 117112149942421) (lf 9150666036628746534988) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023655) (lf 7305766419586253045782) (lf 2023655) (lf 2023655))) (node (node (lf 123708011454609) (lf 1053954472319729740) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042021443) (lf 9150503894947532996662) (lf 55531042021443) (lf 55531042021443)) (node (lf 1826911) (lf 9150639028225121796196) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 7674737337554715590692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13490004101) (lf 3162463) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 1026915279751708712) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 9150593969139103825978) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805324288199) (lf 7674638242969750470664) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940553) (lf 116557292929064) (lf 14026940553) (lf 14026940553)) (node (lf 12416606357) (lf 1026940568519524392) (lf 12416606357) (lf 12416606357)) (node (lf 53331750395977) (lf 9150539933640156676168) (lf 53331750395977) (lf 53331750395977)) (node (lf 202317723467824) (lf 7453367388276404027404) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 102815008776339) (lf 1026922978950807610) (lf 102815008776339) (lf 102815008776339)) (node (lf 96111964126363120197550110) (lf 8634058105779951190060) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 118211661586583) (lf 9150611997831264501844) (lf 118211661586583) (lf 118211661586583)) (node (lf 1941725) (lf 7305649328194964455450) (lf 1941725) (lf 1941725))) (node (node (lf 1351717) (lf 1053958870366240852) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 8412697182392592056374) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967070935) (lf 101165137092630) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 1044943976341749798) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1044957171152568368) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 1035947770123173978) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118210990497987) (lf 7379562422871689527354) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709957996704) (lf 127556503167044) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046280383705464964) (lf 3441003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 1008908577555300392) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 7896161332227578953792) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 5903624713299868942348) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5704425491) (lf 954857688062918700) (lf 5704425491) (lf 5704425491)) (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085524113) (lf 8634103157169387765832) (lf 123709085524113) (lf 123709085524113)) (node (lf 974899) (lf 1044931880505704468) (lf 974899) (lf 974899))) (node (node (lf 4228128799) (lf 1116998269764829248) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8855274924974350483510) (lf 175926223028272) (lf 175926223028272)) (node (lf 1549291054145634376) (lf 8855491115348650704982) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3227913) (lf 6125057710773940551712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8191246189211708604484) (lf 1409392645)) (node (lf 32438613270563) (lf 1080987064931844192) (lf 32438613270563) (lf 32438613270563)) (node (lf 5436416071) (lf 9150485882748046737466) (lf 5436416071) (lf 5436416071)) (node (lf 8634112179769926238370) (lf 7674521149379438624776) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (node (lf 91882494582086001678942224) (lf 954873077803057192) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130306155323533) (lf 9150566950839874437184) (lf 130306155323533) (lf 130306155323533)) (node (lf 1062978719843958954) (lf 6125012663782550487052) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12282159251) (lf 918834388870463542) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184567) (lf 8043645201829859950636) (lf 136902151184567) (lf 136902151184567)) (node (lf 14295916691) (lf 8265123241897275113548) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 6494001593950499291158) (lf 958549) (lf 958549))) (node (node (lf 14966579351) (lf 1053952273028038728) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 8265042165009354391606) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867210) (lf 8486529217773582450784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227927) (lf 6494001601647080685604) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 8633913991695816810634) (lf 1080992562758418538) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107132035209) (lf 8855401027962940342330) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 7305649318299359805448) (lf 1892455) (lf 1892455))) (node (node (lf 2214731785) (lf 3383707) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 963886874261880872) (lf 3959840803) (lf 3959840803)) (node (lf 14027448523) (lf 8412634141893413404744) (lf 14027448523) (lf 14027448523)) (node (lf 16175128751) (lf 1044926382410612748) (lf 16175128751) (lf 16175128751))) (node (node (lf 828750302433935496) (lf 1080963975456096310) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 8043735273822407524396) (lf 105015911211163) (lf 105015911211163)) (node (lf 117112082825364) (lf 8634040113371674230868) (lf 117112082825364) (lf 117112082825364)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 2885984291) (lf 1117004867103031372) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 8486457137089800208438) (lf 55531042086981) (lf 55531042086981)) (node (lf 105784551419033653416149022) (lf 9150666053121420951658) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211553) (lf 828759099599880230) (lf 3211553) (lf 3211553)))) (node (node (node (lf 106507) (lf 3408225) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 900819985864507432) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455107) (lf 9150620990736868098106) (lf 113813212455107) (lf 113813212455107)) (node (lf 127008828350631) (lf 936849886690279432) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7674638256168252833928) (lf 119856096297000) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12349489300) (lf 1026943867054456872) (lf 12349489300) (lf 12349489300)) (node (lf 101553310987325458780586000) (lf 8486466154184659615816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177937) (lf 5682272796012252938260) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402512576650) (lf 1116994971229945914) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 9150593961442522431532) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108007568553951430) (lf 9150639019429028773972) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577716415) (lf 1044926383350136858) (lf 16577716415) (lf 16577716415))) (node (node (lf 10773348921001831055364) (lf 1117009265149542484) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111747289221) (lf 9150566945342316298294) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 909811795379175450) (lf 14967038159) (lf 14967038159)) (node (lf 3375405) (lf 1044931881982099498) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p37521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc05a51a388ae01ea8d0c53320fd467e07e919d89c6034a3d3c7a70129466e0419154a33315c48cbc56f20fd465641e879aa32722cc41c88370749464603484530cf210ca3f0c7e10395211642280b4a2370a5c88d518f81fa450a425c8cf1095450e045829d01a51246046849090830b3406947b1816a450c09b47ad816a1eb43d888cd117e1e6c4208071000e105224ac08d09294636034829f01a5462e22384fea30f06940409186a3130c2c3f65187820e0c2c8aa517fa2fe12528c2c641041d460e01b8094a30301742208416a2fb45f405a517f804a034a8bec7b10f3e01ca3dbc7b7016945ee02e8136a12b182c84a517987da196a8bbc7ad0169447688e821ca2df45bc05a48b791aa22dc39551758e1a0b5a8b9c05d046600ec037480b8f3e202a8b8c0df046a0a4c3f6514b86720cba893c39d05811fb602e914b10f61fb410d800f000a449a8a5c05d0f461f0c8a54845908a087a8b7c7b31053229c414516d8e1a0b523fec87b0ff945ae3819096908f20b442351698e060b5a3d3c7a701691ebe3d780b4a12b02d428090950f5944d60f191348f571e7c3d55167820e04d2123c34f048d459629b85d90b55444e0349112a2c7020c123423984721fc4464514185660e9240dc8d510351f863df87e08ff7229c3fd427f810e03bc13f9140a2c30754310515f918a20ca8aec1f70605456e14f8226a2b31d943ba88c311aa234a3f8c8b10fe1444e14f911290df2354437482f85760e7a40cc81911be20ba462c8c711891ed63da80b490c323544305157873e1e663cc8818a2770edc076913aa2571394069479181d61e4288bc0bb0182445a3fbc0b522561fda3fac8cd0fe91fa645f87e88f3f22fc3cf514d80c208d48a6515580be02d48a1813aa2a7237c40c514d807201ba3d4c8cf0f5141fe395877520fe22d2890c72b224222128a0c051013544f646787f6908b45043f447e780c245323d3c7ad119a1e9a3c8c087008e026a3c6c847016a1e443db47858fce1fb43c2878d0f36211489e51518f6202d289ed13d00e5453e45f8840a29b078410e514b80de000c09a51498096429a8a3c08d09be034a8a2d143016944fe89f80b48f7f22fc3df51438f7e450645f87b0a27f1ecc8628134901f1e34407513d800e105a89dc087222d1ef646687bca273017c01d80df226f01bc88cc0b522321e6a89ac2ab00d20c641135133914e1f2a891d1230fcd44c60d18134a25f23343f347c7919e1f1a41ec8cd107944b605a87c72257233c3d741838112060a894c0bb05a11f063e088a70fd5449e09a806f224b1ef4891c8cd0f351ee646787b8a243237c45a50b7811a42da88fc78d0fd9227646a889ca23b1fb405a878d0f69061e0448186a237078410d41878222061a88cc8cd0f59445e027809aa22b01a4155911383c6089a888c0690556078c11448af8dea1e563ca88ae88b7013422d510f81ea0b52886c089030d442e1f888178ba6156a3cbc797102d07be0f681ef0e7120be41783a0a213051c198510782e606423c9c8c50f2620cc1cf510585620e7a881c0fb03b1440617182fe90ff1dd4307887f11a541a63aa9068867f1d5419f876aa1ff42ec01947998f3220ba87ec1e500a2083a87dc3a1062243e6417881191be204243fc8d510fd43d61a190f4a1ef0b9487ac12f05fd43ce2e68778917322e43954863918e218a436c86d11be1f42878c0fb076d43be43a8883104143b646f886ca1d71a3c3b350e981f20b42873c793102a0c42872c5ab21c71cac43888c71171438686f8738858f0b3c16380d2a1bf00b4017863ea1bb07cc154825ca1b70a9c12d50d98ba61b3c1fe84c48a5f1b142e684870989149629280bf0a5d435e00d802f080d43561b2836921a7022c0f282a704b943461c283648b0f0f242c350cf811a139c1e48494a19b1d642c24825919a2092865c43f1d254326035842f0eba10b2863c843218b229c3e04677885e19be33786770e71430e17282fca18303140658032a17f1cf432490bd8eea222446388d6a177079c0f48738a17301ac273842ca16f13a424a50b589e2034a859c10f0a9542c62e884caa15f1cb43998582a15b06d4301476d8ea21db243bc8cd10ed42ae2e884cea15302e406381d8a14f019422f807aa14b1b4c3bc50a38e9e1daa850c4e30a59427e16b909d819a076284dc06501ea01ea84cc06508ba01ea84bc0f9075a0b5a84ac8cd10ad424e09282010065161e04684e7091916062c3872f0b01424630b8778a11f18443bc508d811a0f0c846444d89c201ac22683c1085d116e03280f708b601ea846c4a909be1232845c4e108aa10b2844c5430a8a1cdc84282fca10f1dd41cf88d311aa20c2842c20d040a00ca841c77108ee42062d4877510da41fe46f88d084bf0aa412f507d83d6096a83dc77108ee1aba83cc73b0eca191483bc8c3110f2354443507584de41ce3ba880511622362838c6d320df17443bc506d8ee211dc2d7506b8a16147c069506986821daa833c11903013646399872f0d120ab41134d71a0ce35c42c78d90a0cf164c2cc8d60a0cb14f429f8032a0c70adc37d50618ee60b741b78352a0bf07ac152822ea0bb41742c98595191d4176645859d1959416e82d8bbb0b3a2fa282dc5930b2a2efa82cccb5198e164464c5057856e09ba82ac2170471414e27c84fd1a91) (ReplayFast.packedGroup 6 0x1d643a78a0d0b26296a936c9d524d713ec2515269810201fc933c1c90325499604280830d921b045238a5124c7189c35852618a6a16ba92fc08701da034a92ec5cd0b8922d633388971169496e029809ca4b30d3c1be50ab892212541e190aaa37f03ec8df52578f5220fa92ac417232a01ca06dc295073a1ed441583768083036c24e80410f4d494e01e843d082e49468ca8070a023110c2249010a49f0a841d39174a49b011c04e524b85461c1427286eea49302242f985ed01a6491e0108180a48b06dc088817e8b7316e48335243822e0b940bf524181ea42660269098a47f06a41858134a47b194c20685cb0ab948ee2a085c90bd216fa91cc10b246f06bc0bf5235841e48ce17382fe81bb0374020849f012947a636191e8a36f05fc0c181190b7d18f631e91b68d0319ec3408738a46318fc39c522f886a1192916c5ef0c3148ae1e683cb0e711fde0418299069e1fda914d1230439489e43c85e4a44b0f1c203522389c210ba910c56b026d487e0ee91732246086a90ec2e305f945d607e9174a43713b421a5219889e10ba90bc067037a034a90ac60d1f31484e3ac85ef0f05484636286bea41f0a8c069520d8c5e1952905c2a30e060b528d4c067235148263858778a40f03e429385290e164242902d0910a4d480e00b809ca403174c3bc51ff8d961de28fec38301a547ee14086bf0e6a0bfa8fcc2a10382467a85ac1c1216947de29c910aa3eb183427f51f3877610528f8c6c7051547be0848148a37306f403391b8a3db0f1c20550b5855e42d28f5c4ed0af610ca8f4c62f0d7d479e378869ea14f03dc85351e58ba615728f1c4e108594786227842ca3bf04dc3e082208f1743143c54333a3ba03b419951dd8e0e1de28edc4bd013947661aa91d7a2a623428eac3c1080d474e0188408a39b21243db879b108e47328e8d0bb041d473e2258074a39b01cc0038414a397208c39551c9878210d28e3c2e506d147160f0912f0fea086c125830706960e628e1c35120fd47061dd8416a37f18540ec51bd89c210d28d9c51d0e1d46be289870ea3470f04227840aa3171b143bc5187910620c28c1c6530815460687685a8a2f70d2c1cd8398a2ef0f0420551718eea20dc1d051398ba207621e3c3c7078a1ce2893c06f224a44c288ec2af0731432e42988d6866714b48d9852886570cac3988332827706b409d47a780fe1e9a84fc0612239211603088448cef01ac33b478580c61e12849c19d227141660959092848f020c12348df81c6462a46ec295224d236e14d918691b303e484f48d5a0ba4162469c19d235d233e03591a2919b06748bd48c7833a45c245fc4d5230122e603f91829163112c865407380ba01ca037c05d00dd01c602e807080eb017403a46af8ede1aba358c76f0d611ab63b786ac8d571dbc35545b18ee216c22d6c7710b5916a63b885a88c8f1cf4323421b80c2086a04ac07f01290926041824882eb02040ba441980c6106220bc063082d11ee042847a882b018c20a441b80c6106a110c06104410876030821c843f018410f413780be04da09cc05f027104d602f813488f3021423c48a789f612822aac73f0aa9092e041824a88fb021423e47658e761d921a9c77306a516be3b885ae8b571dc42d543598ee60d621abc77306ad0d563b983548c931cf432446438e7a190a322c73d0c89228646388b8912b231c44a4815918e2052444c8c71111220e46a88d2909f2354427480191aa20023e9c8d50fa51e2645f8788909323348bb4839919a212241bc839106d208e41c8822900f20e440347f390721fca3edc8390fb52206441888090eb220c43a48679106219a429c88310a51f6644187d8913722c445048979162225a428c8b110a1222e458888a8f1f237c3c7489191be226a43ec8df112120b6416887c90d720b4435485f905a217a41dc82d107521e645388788fc7229c3f14787919e1e1a3f2c8cf0fc91dd646e877491af236c3ba48d391a61dd2468c8d10ee922f646c87749177235c3ba472b917a1caa45ac8bb0e551e3e45a872a802b1e3c00a478b8f1600523c4c78900291e1e3c38014a3770d3c0d2829906ed446e030911aa263041c02f9130a32313848c8515b80d2456a8b2c77122c943ae3a9876aa1bb022c86e50db8116436a845c06b21151236046848c8147021c051409f810e027a113c069044d123e046848e89270234249422f80d208ba115c069045508a60348228845b01a411642638116098a12dc08b04b50976045825ca0fb022c83e426181160982217c06b085d05260338148813b021c04e409b810e026a050c087014101ee032807aa0cf02248334181811206020bfc08902fd06160448184886301ac218443380d610ca216c06b08591d463a890eaa1730f2485c509b8096426a8a4c0f72291417e034905ea3730abc89551b78c7600ca8dac609039520164588804a29b03848a651b3897e42428d8c20f22df1b3c3bc51678da60a1a43dc29501ca0e7415e47cb834a018418591668bb702043e5413b8bb604ec3e1882b06f9176e2ed916f06f910d603584348f9705d43e5824a8ff71b1c14447cb8ff61f2a415c87b10552136416884ca35f040c09a51ad805e10328d5c0890376467a8d4c1b101a5469e0f1820ea34b10942c247f78fee092a12fc08b04bd1ece032804b00f5169e2d3907e816b)) (q (ReplayFast.packedGroup 6 0x5247d788e521d6260439d8087011607540a583ab12ea16742cc896912de49e429c8a550aba25cc88583d50eee1dc44b58289122e024c45e8851094e129427d847712fa4bf636c897aa5f7221c44187210c893bbe49b80c1004e05247d788e521d626043a383b303aa052c77789749f5f009c060814f126e05240618347068626041cc8fae9f6b3c240c78ec49f6306240c58eaa9f5f4bec7d6c7471ddf1cec2cc896f24f225cc4b2c77122b1239601380c102922394875898091cb259449b8027018205240618399011a0224472816f1c9f15042fb85c691cb0304013814901860e6405b921303b105be04392fd0f1a0dbc0b789728f1b3bbc0c58fac82df4bf40b788e50aca0234043807d06e2484c4ba81c91da23ec40c685a51e263ed40a6857b1c9e3ebc06b859d077e13643c68414a5fb02247b58f8b03920dbc97dd21312e94be615281eb04514bde07c92f503c6456c3af829f05a20eac17182ff02960cba97ac29f25d92b465718ad107b62afa979c24111a2454c1a941f183e207cc39c52f18e7207cc1b452ef81060a443da52ed83c608a2975c0fd0a5548661e09218a5d303e41d682d0a5cf041c3d852e5891e12542e69294a5c7021426d8848a5c30a6c0d69150a5bf18243068e9483f708cc0ee81faa5bb15dc1e58434a5b7181c2f252d983720d7c0bf52d781f24b560d980d2a5a717442588778a5a303e40da80d2a59f13bc21952cd853a09dc965c1e504b54b263249077a0ee1d9295dc06725754b1e3138646a58b4acc069808906d1126e24d84991d594b0e15b9086a5831bd495fc795119149469288414a57b168443587a4a57701ac2c052b981f603b475952b78882106a95ac44b00e14ace04582a701a54ac608181071d391ec602f87b0a55f016401952ad8c6e4aae3af8738a5530a440ef826704914a9e06880bf0452007403d52a5836e04440a452a389da10ca944c4e7251145160ce914502714a860dc835f054e0e6216cc35f21b50b4e16c80bd05a547e60ea85cf23f14a7e3128644a53b21f4442529b868e0eca94cc5cf0ef14a5e2e7855aa52b15042e05293821605fa948c3f30ca94a3e1b683b286af1dd44118356a51b14ec2ad528b8d821de2944c3c9085d47e6310861b076e47e41d952879112227a3a9c75324f9103e364870e880b101400f840ea50b22f43ca86faa5070f0c20352818e6a196a93fc86711ad49f61a3876aa4f70d0c3b552798b9614ec2ae52778a76158293ac209060549c634b8654a4df0b94181526b86860c12934c3fd0ac149960a387610b1137fe3b0832e94b70fdc52ac5390abd29461fb8562948f14743104a37917a226c3584a218e66195c32a8059078a101a506c5390ab927ce1fe865a93ab1d840a3832e932f094c1b4492d8b9a121c2df49078fb2235a475c761028e160a452c63300651c5e38d86428d5f18cc31880328b67224446844a38a7616fa03fc5b3094621cc402807f01061abc52886c30d8e49c452346af894621cc44d86ae8b6716cc51b871714421f5e2e487788e2f1dc425190ed0b6628dc38b85cf13e61cfc4684717894621cc44d86af14a21c5c52a87790fae1b1c49648418ba2462a3ebc4a310e6201403f808304e20ad44834717894621cc44d85b3146e1f5c4ea85d10e2d0b16162884090ab1d143b247d781061b6483d8a508e2f128c42a88728b631b8c06944a38fae16cc51b85b10e2e128a451d15f07411bfe37f877889471de4040808500fe1b2c93289d5114a228c3ed88530946064c27981c30c39215644d92650ef116c604080850bae17b42f78a21141a14dc2d8484f855e1bba3ebc5b3146e1c5c3eb8a210bda213c2e185bf0e5e1e0c157899703720abc2d98a3711d601f4042807f01061b9c06987790d6a3b94078925f0c39213e42789f30b6628dc2f6885509d61bbc15787830eb21d3c506858f14b5265e377897989ca1862427c5b3146e17b429d85bf12f21d043a78a5b0eca230c427899713aa16cc51b85ed0ef212b430c4997810a01fc25184f30c3125e62d98a370bda14ec2df8783055e13ac37788558d661de23ebc5b3146e1c5c040808524c216b42d789f30bae14c429b8a0d0eb215fc30c844d0ab51c5e04080850b92173c510926113e51abe04280830d5d16ce2d98a510ede021404187170fae234444886ae8faf020404280830e7e1c4c38a89f30d62172c4518a2110ea16ba38bc8550ef116ce42a87790b66265c040808524d21f5c3e887db10a243b438b8a210ee216bc38a87748e2f17344ea926b0db229522d9d26f0102021438b8979070a1e0c2eb86d914aa49d451085cd0b6a16cc4ea8dff1bfa432c9355275810202143b885ad10e621d442888d724d61cfc4ea85d313e549ce428887290430b941b147178ee649bc0408085010620841ab835906da1c5c3c188bd11a2175c36c885121da16b452a8a2124d617344ea482181020214410882310ea1dd439f871513e616bc2e58a2090ab215452a92650d921b044488a4714a21cf43b788d0a4db0aa4931c1e504b92156936885524d6275436286cf14a2498c523526b810a01fc9354855810a020c42a8a470d861abc528485590aa201c03f808324c629443639271a4e224b2931c0850106498a936c08500fe228c44d885324da1b143678a51148e1dbc39e88bca4e309cc0fc8906a4df) (q (ReplayFast.packedGroup 6 0x24e453289cf1266292c1208a6114a647a43628a4f09961cf4764c4f31bf322f43ca86f294a7299452280c5016e021c04489df0a563b22525c773011602241ac8df923ad273e5328a45018a02dc0468089133a29843bc86d313be14ac23b84fb1f31267636387789273258c16e80c3010e022c01486db0db208bc52e8a610c5224e44c3893313331b34144498784820d64356881f9136207a49cc08b01120b2c49c478d8182009c0a4816f11721bdc4b1836d11ca0d5c0b980c3011600a40448f8f0f1a261c36d822f14ba24e64888939042e3de24c3c0c1004e052445c836d13321e361b68f8f056205bc37b87730f1a4c2c5328a4f0e7a22be45788bc9273030c05b893305aa090448cc6d914c1239601380c11c9e052245cc34921d50d5e518894b06de43ac1a4898e82df1bdc3b980270182052439d816f06ae0db452588e512320d3c0b989391c9e484c45c8f8f056222f47d788050ba609c404989ce9273393c49349198182009c0a4836d0e76484c5298f711dde1dcc06280b7010e0224295898712720dbc4ce89191d9313ec0498ec89273257c48a8939056e3c1627d928494a70db44ccc0c3016e0b547c74909917a23fe445864291cb292c37b835706da26647848f8f0182009c0a4808b0112393c36c870311ca24544ad894b048205cc7c248e58052030c060802702921b6c1178e4f011624241a7817311fe239451149098052030c36d822f0db23c144848a529f1f0ec40a983b4921302244848f67842e3dfa782c0c1004e05243ac836d0f0615ec909808b01123d9c0a8815307621c1438184691f1e3c127b3c3b507661c14381815508d2297c1208f059256167448e4a5f810e022c0448ec11ece063c782499994961bdc060802702920d5c1b6873b0ee602dc72792130db61b6445c81d91dde05cc52f836f133626644c989189f5b226c3564a5f8116022448a893912b607241208f669497021c0b7877701160a24525878d0182009c0a486f706ae0db405b8e4f24261b6445c81d90e0a05cc52f895b06de266a52fceef14be11dc4c38f718ba63eb24c3c98706de24fa52fc08d011248547b84a4b8dee05bc39d8773261622f4445879526061ddc0458087051607dc14482b10dea292c51c8a5ea627022c986c087051202dc16b530382de0d5c1b687770116021c14480c3016e4c0a985c7770116021c982c20905154c0e16b87770116021c1458289011a3c241a191faa5834b043b252918e8e4a3e39d90e78ee645627dac8c30ec93ec63469290932718a412085b38b661ab2472c2171fb91e363bb808701160b2c14443578f1a1cec37b8773004e03040a481331c9e23940a7814b076e264c36c82cb1f6205cc986895b06ae24527d8c7731296289449382dd25e5264e1db82b11c9e1cec7d89303025e4c344c94fb19c9e1dcc2f7861f09e64a144af8a2d05ba4c127c7c2411f05239637b88e50f19390e0b98a2491cb009c06088e50292393c099873b0ee6220c3ba881310460d540b98e43129523961a188e486af09041ab4e4f811a02247274f8d811a249c91d892a9edb1d1c16e83110f2e232c3b24f158e6a0c0a784c14f1da7052c1d94e438e8e0c4251cc6270c8925d63b992f28f1b1bdc06180c1073225d449c873b0ee6021c044888310620e840e18903029e1e347c549758182030c1cc86f7004e052405b808d010e28e445c923b03b2240c0a7878d01123e2a481c0870112390c48148b9917225d251cc74705ba239e099930a8f570db43c1416f8182009c0a487ab02de2834473897514723eba721cfb11e2a063476949758dee252c3a382dd0266030c06080870732263c1b7897506223ec41aa898b9036204a473c0c1004e05240b78a0d0dee030c47383991316484c4c9498b804e03040a4898b24263eb24c5c13302e6021c0448f091d8a063c4ba898a91cf0304013814911ce28e60ea92fe92073ed47b648e78182009c0a4816f141a1bdc94789930112009c0a880c1029228340a98173018602dc01488e713d60c142cd89b71c86089c4818f7d042e08d47c98a391f0e1a443bc828105a9239e3a382dd02e604cc8738089004e05440a980c102922834046808700fa0db41b983750b32167447387590f0615ec7218f8f1d863c1c7c6803901ae01c426c9118a51f0304013814902de283437b899302660d0c947930ca6231e5c465530fa1360eda986c74705ba4c2e0b990e786aa439c40e416f8182009c0a487ab0dee052c0b7836d25fe4c0c097873b0ee6264c984c2dd23b14c1e39d93058ee647660b991d8a60704bc7d752ff8bde186a3ecc52d099505be0a5814f076604bc060802702921eac45c814b029e047439d86f70ee605bc4a1893902e614d446b87d910ea06442d581c90bae186c4a7416f8f5605bc4c5d213131522e60a580270182053c0a4894b02de263a3d5c08d011215042e24037806e01c43d588b89f5f279c2cc8a18947b27dc2cc8a3c9327250c2cc894e9317262c2cc89929f5b3bbc2cc898b06de250a777c99306de253a4bac74705ba0dbc87d48e585b60bfa37bc9370182009c0a48faf11ca3bbc87589810e76023497f897d1f5a25d491d85ef12e6187c3b884f3117a0edc3ca82b10ded4c0606180b705a94bfe97f8fad12e94bfe2f7861f0e0a0eda7d6d0eb130216644b7812f1f593bbe0608eef004e) (ReplayFast.packedGroup 6 0x10344bd897307be11dc81444cb8e8e132c31190788bb701f449b834305fe0c14398873503ee08242ed875312e61dc43b58eef1301176e03e8977126e0d0c4b784cb0ed62602265c08d01161d1c964907907be189c4b5897b0da61afa03ec07d012226041a189370e8e05bc265836d0eca1d1c39d808b0112230c460881111061dc4392876f1c1637dc6fd830f052e07840d181070bb5132e03e84cb12fa0d0c49b891702de030c05b80290c1d234e1fb84668c1f183c478470ba45201ca307c2b5044e0b547a38fdf0616401a265c07d0122260439d89371ece230c441876f25f906568028ef304d2403208fc1d5076501f61a190a3032a047c03e83431266132c2e8860f14be28c2307c93305ba05cc4208f0914c1132e043808913be024c797860f1461065603e80910686047c16e819509961d4c518893313be021c04480930c1f05cc76144cb8ba6132c8c58a60899724cc1208753146205cc525419580fa0244499811f05ba1dcc1a189ff0e7e065438584cb117a226c3078a610482238c52e86ad0c46189c52786cf14ca291406280b711a63ec429649158d1a1952469c08d010e022c26488d307e613f44e448e38e9618a483f460f811a022c36286bf0c4618d483f874b14b9132e03e8091032a2914499811f011a021c36588e30996173451881730c1e2462471c9ff0a26165c4e4470b811a0224298853524ba28c20cac07d01220d0c06280b7032a238c295870b0d2e2452385c07d012224cc47180c5016e14ac36c8a6113be27fc38582410ee624fc4a1c09304e51c2e03e891900fa277c4ff89330686021c0158019011609044a186c90e16293c20683df1ffa09b4771494383ee2454492c6570e6a0bf2471c34300fa02444998195148a023404588e314ca24548f48697124a298249fc73f20e5245648889df13fe24cc01580190052293c206820f07be07e47e848e393be27fc046802b0032022c27d88d314c247a4527840d07be40aa469c241200506564ef89ff148a031405b802b003206544e4488183f219223c5c6250e7a41fa239c7010a5908fe39b82fe832b149c20384f707b240aa08fc07d12c602461a190a280fb0d0c0b7891501224a444a789d300fa3cbc4a5407d9286238c39d8773010e01f4045808902e61dd446887db21da22449308881127e024c2398ec11d7206540c9823f0242047c3c588d2910305cc2e8888112b6090452587290d59275e2e88efe93a71d4c2e7894b02e6021c04580891f063b0c120809312b6462c49f49cd83aa058a4a3c5390bde1d642c1493983aa0eda493c5110c412206046808b23d2021c01580190d8a294a37bc3df0c85183e16e8f0886e71b243bc4091922a1cec3b9834302de166404889430eea23443a987db21da252c0b99165128e14e42ce893d221624fc0498195032604740e18162812316643028915068605bc16e809106e61bdc2c989e31c9e3ebc0b9860f260d1bde0b78343122a16641b9873b0ee60244468887d0eea208c16e87470dee0d540b9875311011bde3a9816f068624542cc83730e761dcc04888d110fa1d1c37b81731103220429c87590b0a10443728a230c4a1992440c59314051bde0b78343122a16641b980910c1f0db448a82dd149619040b780c3010e006401480890dca08bc10786f686e71cec3b9809111a243b416e87470c0a0dcc3a9860f144a390c8b2859d124d183e3b988d1112209041bac6270d590dce3b98775100e2344046808913ee0904313897514961e3c1b681730a62279c92e89cd0762024c15882708123181439d8773011a021c03e808b0112235c440859d0b26024449391e913de26ec50487530a722874885817313a6024c761409185ba09044ba8f831e863b84800837506e602440c592e709a6136c3074927810e022451e8a0f13821d4c29c8e432216275c76149258482401248ac915124e2492495cf131e0e062c7544925924216644958f7502e63e342c78924924f0d0c06180290ea6249c113891505ba1d1c0b7808902e63ccc7be830b12713dd616e87730e761dd441183550b1e0db490989249dff1b2c77f4a53899a132c288840a9207021c04586d126090d5e5298903069e0d5a7b9c08701160b2c4cc4f718eee0a227b3c7470ec93cc63ae91a49e5f172452f4ec58b9e28324ebc09313ad1bde762826b0dee3dd2762ceb91d7e0c2c7624f0f8eea1f6c0ca4357810e02241ab8902927324e41aa49578e8e1d0c4ab4f098482292a77fc08d010e145c2654eef8e8e3b3639d915894bf023404485ed0b85294e0458a5f14a6062c0c68f0e94a7297c043808b1d4a062476649cf82e63d9a49cc81d118a1d92473c4770b511d4e04680890b961d4a472c36d24251e36313824108ee1ac23a9c53b0b891c461208f788def3dcc1858f3086af23941858eff1e5e063c75c416f8ea60d0c06086f702de0d5c01381491c9e1dcc875896314620b740b9835510461e3438887748f1b1bdc1ab816f0182009c0a490eb12c60b7472788e714611d4e1ab816f0dee009c060814901860e643a9878c8cdb19b439c478da1d602247278a3102e63e2a3a9c153029e240a1abc16f0dee009c060814906ae1d4c3c648e5810e02247b28f03031e3afa3c6c96306de26821abc6f70182009c0a4816f11ca0d5c0b9836d0ee60234043808b1172258c16e92130f1a)))) (q (q (ReplayFast.packedGroup 6 0x1e9a872c0c901720b5a865c0cb01721c1c2568528a053009400b840b0d9e101a7fac5290d9e1a927ebc025002e102c8b784069f1b3e347708fd714853e667c68ee114863e647ebc59b13d13e6609784729bf701ac0348dfb1fe93ca62258fd69e3b112c826447388e601ac0328e2d1e3a3c9e2258f269e3b019403584731e52019c78e861502c13c767c684731f3201940358e2d00d23c6421b80cb017214b43868e311e3911ce22184729c6308d4480447380ca38cc0328e31205210dc2398e2ea053019c032902902c142c63c788c0a0531854717c43f1c5d4026421914f218a45440048136a00f18b432b50018e661cb42c24d519aa239b27fec1c9133d3f4635286a30c5a196a7e5c0c901721c2435286d105a93f0e8ee852c9f6318943214faf853646227ccc06b1e553e3e2e98a0c9f1b3b842ce85970b2227f47898a149f17110c8184f83804a005c8c14f7d8f7a04d27bcc5390ba649a27bac30b053645127a3c025002e1b2c36484089e87068c9734f33818e491a789c7591b3d3c262e587788027004c00292549e0f1b2432a4eff85960eda505ca110d1e282a771c6d10ef11d9e3a787669dc30d1c8514eb9a152059a73cc75506763112727c3bb24a5390e4c682bb1421382e035806900ca39a47e182371fc137ee035806900ca10fc2258e689bef37dc2c58597135937de4d9858d1409367e03580670a7216126cdc94d146a085c4804d898ba6462a505ca0b128a085c47d4d69819602e429686cb0a4d35461188e7892fb25f472b4d43846a08cc7e54d3b8da2082462fd28105f93116034806705c60cc25eac2331d2d2f1e0358069173f18b43444b6d80d6019473e8235201111ce06580b908e5297e034806707120caa52ec5950b2623cc28e890094af1e844218441082a001c0384a538526427a3c2c785043929260d181a521f528f687c83a094570eec21d8414944f007c012802b006241942af49dba18210ba4ecc4ef085d261e33c92ec92fb3eac11a8fa892bf0f0c246492f83de089a23ac5a502e911c62a183d187a21ce21f0c2970441091608a85770291090e075807a82431d0c3a3873b130e484c2f782af024209144a383e112fa2e7c62983970486166c61e43e1930e1cec3a38743242604842f78245128e0e3c5f182af12be0e4c121859b178d09162e885c9048a0e3c5298bd5147a2ff2122cc7d188a31ac3728a3d1901090e30c92bb20d504864c392130e8604845248db506da1c7c38c873b23b104864c39213024229241b6871f0e321cec37291d91b710486524834b130e484c15785ef0e861d1c39d8121182a257c4ae8bfd0dd628f45ea85d1048606cc30d42438ba20e64069816d83ae146430e41219492261c90982af06da1d0c38f871d0e321c6c39d8397125e173c2e88a5d13b2276c3758a57144e28b45158d4301a603543ba88d111ae208c448886706a60d543558245048605b40b8847508e245443c483e10242155252bc71f0e3247624edcdb5147a3542497c9870bde25e44c392130e3e1cec38c836d25e6292452b892f145a28f485289da94af261c90985ef055e29241cb8a570c32261c90982af0e76276406985ef145303ec30d49d993b228f45144a5d9ad228f469a4a578c32146495d80d294930d2c4c385ef0e8217242a08a4894a730543728c189493292494a4a4b89d61adc1e8848e949317bc512d2450b05251e76292ff0296251a4c3c7430e8a1d1c3a08bf11b36261c6c485ed0f060db41c786e518be367c2e4873b0e3e1c6438d877511a2208c44883550d5605ac23685c2930f1d0c3a28d9b0e8e2fc439d898706da0e541cb838f18be284c50886eb0dca034c6cf871f0e321c6c9798b6d147a34ec3698a24947b1c6438d8477143b22f444d86aa930f1d1438d871d0e821c7c3a387431b36284c5088bf10e761e0c2eb85f50be61bb437280d3130e317c1758d9f0b46284c508836306ca08f40b58a1d1a7641b483d8873913621ca50ec0d30a3228f412e80990da6287251ec02d0301261e6cf90831a7628943698b6d02e6261a512c5191b3e168c0b9898716da026450ed0ab2161283e033806503aa0582504c069045200a406949f79186221c32149ef8ee20b740b990e4832716ac436819293cf119c8de846a93a715742b1853d081125de313864292df0ce4880496b8eb60e243c149578a7618542e0923924f1254e24384cc922b18b448a494f8c4a190c2508853111924fe32b865500b24a0a253c093117a2144253493785d204a418148a7a196229a48cc6290d55245e1f483fb0065243600d91ac920b07e4159827480a7014c051460f8686428c307476b85fa1cc43b5460f80fa3dcc30789030d39183e0618029044e01f47b983430c1e257c48685db14ad183e03e8f73011a021c045860f122e24648f486c70d7e2414144828b0c460ac40fb86f511e2191248cc0c501861bba48bc95700fa3dcc06280c3122e1d9446188870dde0234043808b23d21b1c35f8a490516188c0fb8644922f030c014822700fa3dcc1a180c50bb61bbc0468087011647a4363895305120a2c15881f70dea4a7c478c8891159183e0618029044e0d0c52e89631222176e10b8fea899701f449b83430bb604bc26580911301132e481897712de0234043802b0032022c04484cb03ee0a2c17e87770da61b1c39b85c512d6) (ReplayFast.packedGroup 6 0x39a2737d041088e4132734c43700d63c7425c8e669c8b01ac21b80cb1c8a39a49038f1c9cd303248b54e5f8896112481e4e45875a38f63bc80c7017244e2705cf1d0976399a4e9ce9500d6382c1198fcc8987389406c434980d6019406c8e7d09860d223c3c08303c21e1a1a4c06500d610dc06380b9004a005c4e9854d0b2e154c2cd8e83080e38947eb85d103b20d245214e2580ca019c78c49d380ca01ac08e87a713a6389405c8017013a026c369877900d6019425e84c11d1e111474149d380ca01ac799818d1c891e9e035806724f227842c085e91dc227a42ce89fc89870364032806b00ce38f473e84371cba39ec74788b10ad611147488e830c9e1884034806b00ca39a40338e3d0192031c05c87791caa39d414984c303464924722464f804a005c2e78e5e898701940358e8f023a032402d8017004618843bc8e552052193c73a89d301d241c424b86c525a6130c12e8e8d1c4a39bc269803f0f4d3c6608e81609cf7036472e811d1cf60194780c06702c139ee032806b00ce38f430a856b1d2139ce39985609cbb16442ca8e599dc2290a72ac709212d394e18588c69c6b032c05c87071fe938be13680949c5b177c711c82d0f8937de0338065034206ac71a4b6da44e210a529c653041d11ce23987b6897f09048304473905a179206cc437019602e4012801708e612fc06c8a53096e101c2e7852694a701ac0328a531cfa11248134a53888610ec73d40d988e603642eb92bb14a6173c1a3903f13c2166c50a4a5388e610dc25f80cb0172149c2e980d90bae4aec1a384371bee40fc4f044bf88e603642eb92bb14a638bc25f815916da394c21b806b00ce37dc224844b207a3d7c2ac856b13c12db62eb84bf257610dc0328df7088610fc2b4843b13c2156474344bf82b2187a239c0d908e612fc5298e2f16da388c2eb92bb00ca10fc2b48619140a056472a4e2380d601942eb92bb00ce3a3c71e86070ad618645024b6d8bae4aec0358067088637ec2258f5f202a15ac71144bf897e110c25f843700d601a45b6844921f63fb25b6c0d908e612fc5b68e2d086e032c05c806b00ce016c72c8f011e921124070823505263d647b084b923ba0bec84885291e7a3cdc254803b03423d7403792e30f35396623984bf086e01ac72c90fb2021396625f823501b2175c95d89229c63038411a829310921ec43cd800300dd38b62eb92bb00d6110c7188a051c5a182479581591f7938c6221806b00d2019c2b585911e9238c47a04e2d80d601a45028e2b0c123c640ac8fa696db12fc2398b6c9c4708d447d4b6d80d603642eb92bb00d2019c2218f4f1fce2db4491c56b11f512fe06c8473086e12fc87d8e5c897f47742eb92bb086e032c06480b900d6019c0328017004614a47118e751c7a15ac3bc86d30d8a12fc491825d1c5a3892711c0b9086e032c29485d700ca15a421d90fb1ce6019495d80c9002e008c3bc86d30d8a12fc491825d1c4638b68d88e589c5710dc06580b90a5a2814378859d142a0d045054473886e01ac03284731c5e3c84716843b21f638aa790c473088638bc064806b00ce01947908f2b02c20eb48ba4e2f80d638bc2218f269c5f01ac0328e2f1c5939563048e5488e710dc06580b900d6019c032847314a63e2c73e843b241239ec7a3852c9f17294c21b80cb017201ac03380651f161c3429684430892409c7a3c4b92122059a529c06b14a6110c225902e88e711cc06c4e8980ca110c21f8e969ccf112482044738bae10dc035877902b2186c6b4847321ca3d1c3848e671e3a394a733c4431cb911ce21b8d6900ca399c21f83491f9611ca733c4371ad201ac7298f1d06923f2a729c5d7257601ac03380651ca64b7c71e856b140911ce2218e9681b3036422184728c23078484f447388e63e6406c843700d61844224844b207a399c81747e7852e1f9a308c0d908923e642398e890c2210dc0358fb9208243ee3bc84b9819602e425c8f470a51432e119921e9f7303647cc84731d1218448ee80d908923e642398e890c2a184421b80cb019202e4035852921963ee487d9011228b429416a50fb80d6019c7ac80691fda231c18587812071432e05c8437019614a47cc847301b23a2430884b90ef1412e4c482b713f140fe2ca858d13f93a5615882351c153a2621b80cb017201ac224844b207e413c825916f21f53a160d4918881b33e64239843700d6019406c8a531d0a3a3c2228e671d053a165298065086e10fc21d8e871ccf399c0ac86209ccf009400b85591cbf17442034a5380d6019473e843f1cfd03662398f991d12019c032861502ce3e642398e8901b202e421b80cb0a52294c21b80b9019614a47a3908e94a7294c72ec06b00ca3946749843b1d15294e30891dc91db1b343bc40d99f3211cc7448e9505f6145c30a861101b2423c032806b1cbe01a473480c90172008c36986c5097e0b5412e8e251cea396411888ec81b310dc06480b900d2019c032843b1cce38ec7288e5d1d1607740ce877921961b3c36984bf1d0a1a7c16a8e23010a136432f8e7301b208c45294e9588e612e47cc908f1d113966134826d1cb12846508898d056e248a744c43700d60194748843f08763a54744914522df009400b84b70ab2101a8a2c06500d63a4421d8e891d3210fc74a8437019602e487dd1dd0ef212e429447a784d2)) (q (ReplayFast.packedGroup 6 0x476628a80d2a37f070c1d051bd8a8600ca51bc1470b011ac651b87130e2a1ac478cc8730b5d28de4688a3721da3c628d8c545006546be2cc859b1a2d46b62cc859b1a3146961f98914a30f0cbc8c1c1b7022206028b7c0fb0a593e9e1c28fa6a2db06041b2516b88e2125289cc907032d24263128908a1f749fc2aa50dd913a425e45586f2a11b18a451b507d81fa0b5a827c1cd253541262c9859d19d140fe01982f32077151439c5039a2be1d92814c4251c8d397672e8166a04f461c1d150178c52472a80ac8a1113e1ac2808c5110c313fd61f9865a9fdb165c2c58d009faf1004105865a9fab144c34b83f308c93f360d780d2946f1dbc51b4fcb8b2e16646914fc78b2e16646964fc3812a26a27bbc73d1eed06460e481909f7b16446af4fb983d60a941314fa78f061d5c3c24f998e9e1e0a7c6c1c919a93e2e2cb85990b1634127c1c1af03b13dde3b78627146d1f5646287d49ebf016491e47f7834a1fda091c043024527de27589f694af038c52b494f87b6253a7aec06125c13d6626b92da9e8f0a6492c4f41837649221d6c0f9075938ee2798e3a89871b1c261478780c21e1a733c4431ccd11d60d3847492a717344a949578b9e255a0fdc03b03f53cf615092d69e6f03f48b64f338d9646ba123c299048d237607288dc9bf701646fd43bd89a60ef2795c2a322d53ca60da91be919f03d44674243808e090a2dcc1bb0b713c9e35c90dc9e430a9483e4f1d8922123c29d83c30ac13c6639385ae9df713c4762c2a901a53aee39883629d2b0ac41da4e9183c6089a746d07304e13a26175832c9d0b0ac41db4e7d91561bd273dc1f9253d39de14f822c8247154c09147ad8f5a00040069250875b0eb40ec4e7583c608aa737c62f0d86195a009c0e1002539ae39b83309cd344940384e5f85ca0d9220cc3bb083139768f781689cab03c4050487b84ce21ea3c2c4eb05521aec377401380261e121f0c1e107c1391e3ac85410bee15fa722c5f7252938fe2e7855c9c7b03f407c861e9a9f4a7c32286271a9d38ee2208e6e9c6f03d416b4e3586d209dc86a48b19c6a22c474b4e3588863c72717c3df07ba2af2715cd7b07be354a713c8f10de938960ee829b0435382e075924c9bf709dc3298d6983ca083a5e3c739078e297631c803288f30f048f143bd877a126423c4a538ce627624fbc6bb25c927a63ac857e8d2b0b4436682d68c2b1854651858f198d18562c585931951130e129828689730a7c11443338e8618944fb876481b303644f4859313c103662cc858f1409025606c809509861854221806700ca047421b80691c6e10fc21d8e3f1c76390425c83330d2a39747154a0b8ba615824e9c6cf20dd248e3ab8bc68f4f067407287b08e0f458c3fe92ee8c9f0c1c95044bd897a477230bc54b0e71185604a8443012a036408e8065087e10ec2b686151d0e185c34a8a050b3a193a34ac437004a005c34a8f13080d193e38384c28c2f025421d843f00ca185474380691cd63a2406c856d0986047421b80c90c9e185c3d386210c3217bc5078341131a282c47d86f10576425c73b47a78c9e047450a8ec51fad185e04a843f0c2a03642b6811d0b361e9c30b47a98bde160230bc0c70172019401080170302391c0c68e27013641c404e461581b202542b684c3023a38940e187a90c2e185450792bb131a0d1c50a859b13c21e9c2ae8a010e5e1dc449187ab0741248e39d91868f5310dc06580b90a4e1a54502859d0e0f0d1c50a46959f1e3e32320c7bf026d130e06c811d0693019c03281648667193c3bc42bf835607fe2b98136812b0364033809500ca07f608e8164812b130c1a480d9023a10dc06580b900d6019c01280171c8a1c1c04a8f490896405480c8d690a4e101c20486151d8a194c80b89d31245025621b8707098603641a4803900d6009400b80e114a6040c04a81fd066637ec11a8293229a1e6c3ce87a3225e1ee43f2880f1c6a3ca40ee821d0cbe0afc205864103fd0afe34a80b9002e0ff404d826523ce0afa34ac0b9240507f60358437019602e47058f1d1cd2481204aca530206038408e8437018e01ac034805b012a3c740fe8ff720920a4c8a6879b0f7a48fc81d83a9237e38f482741fd804a005c254908d24f2101a04aca53020603847228039086e01ac34a8dfb046a45343cd879d0f7a1ea43dc87e51c6a3ca404a844b1df502560ee8025002e0254136849703fa19042044695823a032c05c8025002e35a42938529080e102476286950ca6274c47d8a5d121d35a625c80cb017212dc8488fc2812b01ac0118095031a38bc13282691ad23ddc16c8fc69c7b06ac9714e359f0615340914a5381c200e4035843700d2019c00b80231e8208d42258f5f00de3d843ce87a30f52203c1998ebb1c6a125c04a826504da294c79e4e3580ce01ac0348f410526032c05c8025002e14a420486f10ca60afc1368f3c8667032c05c801723b60cca6b4c06b00ce3cf47ea8103247d1c1e1a4806b1cce130c1a480d900d61c1c72f4a11856e0e92383ce4500d6047421b80cb017240446b486170c2a158c95d8e3d0e0e14a43698e35142239542c6891e9cab16348254e35868a38d271ed0911ad3391421b8d691c7a0ea4035806900ce404407084491eb23fb481c823505263a1271ec437019602e48488e3d0a4d391672280c91caa) (q (ReplayFast.packedGroup 6 0x3f065dc8bbf0b322f22293c5270e1d399644886ac9cb70f04a1a4d439cca396c6a18fc0a8771674617543985da0cb2a1bc761207550d617382e900650bb617694349ce32d5c5bf859716d139967328e708a4f1394293543585de00ca720ce410ae63a4aa19c09511e550c615682289c630184718542f926e0c0c17380329ccb08dc1188e64a85b3a0480682351fd550ae0a388eb0b02150c217542984120a32884c7612211509e9bd8be4a0934124a12cc991952165c6635049a092166c2cc8c8e9ce33f7c6a18e708f5b018c3d6410d821a043c39c4c7198e2176c54f47f783c21fda70ace152509508e15182d6a3fb1df439c4381870247f2a10c017004a0194035840d08c5507e2a3848ea83b005c012806500d61034233541b89da11a2a0cc58f16955056a0a859b282f163c680541599e616546af54139912165464f4d599ab2166c2c78cf89ab335642ca8ceaa82314d49cc540fa54a0582a06c41f08d1246e04a891aa76f4edc836540b878210c2a04c50f0a464b12a03c6270d5550161c28362a80711dc69e5401a2822b3a9ffc5350a6632aa9fcc3df27f14eee31393ba9c4f07e47135399a73223429e9d3d304e94ff64498664a7f7448494f53f987ba339a9fac3df27e94fde94f8ccea7eb0f7466d53338a6a4cca8d0c74d23414fce29a85371ac54fc61c882a906c5146628c850701a521ce439906c95ef0acc57b53ef858e0eda2d6c6ab10e616b29aac76f26a94fb63ae873914bb18dc52e46398c7200ca9a6c3d526994f963a393e4a7d70fac2b053e980b210249f3c031041d4f96313932696bb164c2cc8b5ca7c71d143a38be6a63b4c7444253e1900220c29efc5430c6e4ce29eec54325594f6e4628f669abb164c6ae53d98e8e4b223c9c2b70f254e169c28884913f1cf444188d1245222ac44886f504ce0dd241dc89f06e91c1e148870687c720ec1f146158c2a32d29dbd3b7258d49ce1ef83dd19c946061ef83dd19b9128693984a0a2ff46044424e278576389c51c4755811a45fa347c75506761a3a9ebc2bb0de94bc6978933ea7ab1dbc85e8976a7a7201c4474b778ee21dbc5bb5193a3261bea9e8c2b720c64f3e9d7839e9b731dc43b78db8a79b1dc43b78dae9f5b22f43138faca79718a49e4c74b042e199a9e3c4f11f3112062fd84810b8547662ff84230b01141628291d8a78b49849e1c8730d554f0621186eea7734ee42aa53bf8c0e12829dec3c708114eee3a6907ea77321944458976a76f43b444253b5a45610d29d9c73d24514d460189350a7630ab449753af8f2a20d29d6c0cf0a4d4eae1599054a753150c84253a7847a20829d2c83122814e8e2a19206a743150c20f83d2a57f4afc37d539f8a861ce29cec4df09214e6e15b88aea73343b42d55385a1da4e129cbc47720da1c9c355539588ee24629c9c2b70de94e461fd8658915321f4454538f89d2123a938c6c924e14e36871906ca7170ab411353898eb24d5a9c3c5350b554e1629a906ca70700740188406a7031dc43b78da6a55718b49554d678ee21dbc6b3537f856a4a129bec2b504dd4dee60493798b2e2f22824d04919454dd6159839ea09316746444f8b97b6166c5df47d9810e023405b80c50fb1356e6ad8f8b20924dd29a8c02d0a964d429bbd36906c5356e6ad937926ed356e6ad8d730b2a33b29bcc58f0b3633ea9bbcd1b0b1a364a9bacd630b2233da9b9c6290d594dc61b2836701164da29b7c08901160d9a9b6c539240d4dae2ec8da2a6d30bc41798032a6cf1d1c3a28ba8a6cb034405f82d4a1a343449ab5363870a0eca9b0c7710ede36ea65ec7710ede32f29afc7710ede2fea902d20509994d7614e825ca6b71d143a38be8a6b30d8c7938738a6af0e143c1535591a243b483653538786123a9a8c2f10c661ce29a7c4771aa54d36298855aa69713bc21651a58d9e46929a4c2eb071e0d929a3c2eb071e0d8a9a2c883263f20c41d24fa79f4e4c7a9a1c5930b3a340231cc75f0c721ce29a0c8c525f94cfe1b48365054e0972900c6cb24014cf60678180a677024c933468b8d9218b43458654a6731d7439c53378ebe2f1a99ac5cb0a76016402a8560a66714dc5ae47938f261d9283bd07712ed4cc629a932f8a66362a996c3df07ba338a995c4eb09214c8e26f9322a6532224419532783f241e2992c5991a0d4c8e28b8490a643166460053058ba24c1298fc3851d754c76299878ea6371cbc3c153198c4a1d0c83c48a58cba195c20088a4a62f0db4882531585461c3a985c75f066116f62de87388ed31504475468f8d1e1da2983c2b1210d4c1628b8618a6071d74212857ea2b31d2c39e9158a5fb1d0c3b252f389d6123a977c05101450f461e783d09b1b163c2cc8d8ca5cf024c46b885309494b8632d86570d2e101a96fc05101394b6e0e49170a5af0ac414352d389be186294dc231073d4a0e3ed883703920da41b1816b06da499c1d1808f05620a2293fc0f1013949a62a4817d0b81253e27b894ea1a31cc48685259871e1d6c3c1525585d64ab2929c3c909ce123a75dcebb0f05493629b907ea493163c6c7524786d20d8c0dc8180a47b02544d952298ede189c913d0bd0c89487e3b792158c4e2872903c7590e71481624a84df099d227e44f888912ed480e91c861aa3cf16742ca8d8ea3bb02544e34983812a260a8edd0ef06b1) (ReplayFast.packedGroup 6 0x467619b9100a2fb0cdc90e43358c4e222c44d83350c891f4616e926706de1f448a98354a2170164a284dff867237fa877d0ef0b553eb639e8fac9cf307dc1464e5980ce4dc4088803280270a4c0094e418d961b4c1694df780ba45f26cdc1ef0455297e33c92189487515486d4a3f835615aca254a3b89ba28aa51ac4d50ada28aa519c0f700ca07048ce4a0581160a9406949d189b20efc20a49b389f621fa4c8c7a100e10dde14d8376929b01ac0338581128924a60b9916492470b74187443d887a4112480c3f724e10ae63ac806b00ce15042fb858881974a74334405b92023964065805b0e060ae2474c57314ad1a4e16e836f061d0ae604a89b30196016c34b8a3305721a4c51a87430eca230c36684730db228ea239c887113a4a7c19ac37503ee08f414342b98d2628d404a89b30196016c34b8a330c4a1d0c993892880b71a4c51a87431f6a02544d98693146a032c05c8017113a016c15c86cd05963ccc36c8a3b0c521ab411e809d05110ae602d80cb110e02544d98693146a02e4035806900ca005c4948e7b14663f544e8809f14be366c0498ede80b71a4c51a87430eca232c41b88c9112e264406588e900d601a4033806500b61b6451d86290cce19946cd82150eb60b8c19a836d0f020e7c1d082b9046a070c74c8df71c82137423946938db6032e34980cb0ece290a065c0cb129a442c51f40cb8d26248c5198a0500d601a473c94270196290a349ca050ce21a4c4a6833918891a4e51f8a05012a26cc3498a432217248c51987470eca23243ca86f5057626441a18a3f0eca23243ca86f50562230c4438a0500d201946a181f714721b9451d4923940a248c346923c9247248c502ce59147e28d43a1876511921e5450293d71321281651f8a350e861d94460881111921e5444b8a5f129a366c3338729061e0db41a183b105621bd2065c635147602544d98733019602e4035806700ca400406c8a0522161d14295907726470f542314a5f866e297a97dc3f712294afe2b280d913fa162c52150ab89221b2c99190aaa51b1a14a18527d8ba240427a3c1a51e8d249e2e88926890317342404fd78da63f5a4f9c6cf13e5254e3628952a4a31724a3151fb8da251b28e2c5cb2519251e2e7894691c71dbc47145a78ee2169a09dc05f02753dd60308f74a27f017c89f4a498336292206dc19f01b5402613b91fa97f70a5c8e244c980be4022263c4c90eee131a5d9c447007a01c25cec7eb0f4201bc002821c94af295c22090c5119a00440019250951f012c87f495b8e7a4bea161c2c90586034a42ac5c9290920be1b6882e8c2749f427288550c260d1c60d4613a4fa52545d9861324262fbca498c190e8a13cc54782bb257e1d92309d27d0c26256ca48949b183652745ce861b0b9e17445f085290b1e2fbc15791b90dde10942c04b9da936306c39d949112b625642eb85ed0bde17d45fd935f17de034c29b8391173a527e46b887502e616aaa4ed49b1836524c93e549b868e2152a48c85524fa147c5e283472922306aa4bc2bb210d52561a18855a4fa184c4ad895910aa5264a4b8bc50a1652541d95499a4260e341c584e501a603f41db5497a146306c2ca8beea92b0e34a4380f71cb921568518c1b24fa2154a49c51d178a524630985950b362fbc5f085cf25fd21568518c1b0e76215445588ad118a1d9438c888290ab2ecc93e84f31832215437d548f80ae101aa41c14905d20bfa93ed27d1dc2306a93ed27d2426184c31085cf290549f630987810c3d25e60d982af12f12c9e07d912a90ab0aec5474613964e21543c181b3055e184c4ad895912f3074c4bc80d290ab49f460d85ef0bda4d7c42a88c30e76220a42ac85517dd0d9e15493f106ce045c0c0527d964e49f25e9c1d7290d2c9e0ea8bb30c261d5c609874f18362f4c60c88ed164e070c97e88cb106e45045474bd38e9e306c0ea8bb30eae304c3a0872f0c26070c3b288cb106e284459387790da21b4c6068bd3291e0cca451c8a30ec9523e1ea83df252e2f82a46c2b7074516c637085b08c2707542e78be10e7e17249af81c31766184c1b691708c27184c2e78be124263e645f7858f1835522e1d8948985464b42a43c38d0716034aa42c5ed0c39520e5f0858f17dd52068d78cf30b3a35baa3fc2a305a91336043808d099951f6044808d0b8951ee1769436a8f304fc19854778e5e1cc408d547581d6027aa39c63107de1952a38c7610b091f1e3e3879ca8df18a466754278ebe1a227c5cf8b284d51b631982030cad1b7e36b86df04c551ae23b908ca5c318cc97054698a860f4a9cfc761273d519e0f19108a55b0b8c9565465848209baa09d4130b1e166c64554638bd24a52a30c267073d517e1f7853d0ac151360f2944ca0771d7481d52e18d924b82a28c08d28a151760e08364a8b702dc06182d0a8b302e406482d0a8af0344a2b53ad81764eb2894c0cd2251515e05f82d0a8ab0b9417f545383724432a01cd8b28063682a28c3c3006550eea1d8c350b363132a1dc5992875513e24986310786196a970c01d00624b82a26c0d104b5512e0818136a8930a9c1315447879e12327e0c067037a04548de81489f173e2c2ce8fc0a75350dc9d44dff828e44246ff9445855608a2a21c4ed085d51062b98f42a87f06fc08d543d888e08ea262c48309894cbe9f9932f1ad5))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc75a83c9085a01e485a552f84664abe754831d1d4547d61e392ae90bb10fc073806309a6021442e8ea7296a555ca979150a2d31e0475a485d80ca03d4aaa8eb510ba067c0cd8eab1d3a022485a485da482126c07a80e700c6134c042860d23ea215c42e88490fc60a3c0e5839b22d15556920849b01ce134c30584ff10b6453caaa5557aaae06743388e9aaaaf52d4031808509a6039c4248857077e453c20b865f13a2039c26991f50a0215b424d86f11d3611743518155214552d6147829105263a94a5a8ea281d310fc75380e9046e00ec039879b107a13c42758eb51d6255562b489d0aaa7099c752555181e64ae4710843f046e00ecaa6554f82923a6a0f6c1e303da0c0aa9fc4dd2a7e3ad2515ca2b08b63ab2aa6c0e300e5552e0ae8ea8aa930aa427586bb0f0a123c24880310b6e23b412e5547863a3aa2aa2ce911d410cbe0a1832eaa870c6475454e9a2623a72308c0830c214a8618388459d4a4a8474e44df810602147528eb109be4aca10fc21f108a44bc00094e8aa83452475b535389524d4aa9fc4d909aa3ac4759808d146554f685a8eaa8e170004005870aaa7719cc75b4245829209140898680a313462474d5539aa523aa2a9bd2f91d4954d611b8ea0aa673aa4a98c15508863882a94d5292a5f06840cf952d9d6a54ae3c08eaaaa53054c74f467182aa3aa2336c6710cd93cb634686d11fa13b0e2278a52893b1dbc24e492b85ba25d22bcc599163915d6761892a83df15d42bc81ee96832cf45a08599168d127e2be8738893b1dc43b98c6889331264796849d1d65126624f84991d61549e1a7824aaa4b13bc9468685006210d2715ce2b1ba5548e0ce856d0271140626a860d087e1402a90c059081900de06b8036827b04f408d551f82f6397a7f5c7b10992004420a4fd39fa63fac1198e80aa3b0da40dc8362aa37073c30f54c3839e186a714ceed298638a2a8cc1bb0b6a060a78dc73906b61afa719cf1f1c6608d478d5517822e05faa8ac44108723a2aa89c04d00f54ce629c93389dd711dc503c0931dd527ae16e836f12e9278e4f1858f0b32281a4f1c9e30b2627aa266c6cf099925ee120897a9dcb1b2494c497b811a021c045808901263b94760847702e625ea266c5d307fa1332a88c5cf14a125ce3b8877312e54f0e29c9462a43f04bc7c74f6988ee4f0c2d44e658e7a487a3ffd465048239943ff4f11a2a641824ccc08701162662767cf111d9e06347b4550f8ee607249a2550d8d9e1f641f984ccaa17063476555098186030403e8398a38f022c04491c6aa0f15042e348a58d9e2292a82c73105f9540e36786549ce7174c1fe8e7313e554063b78882a95300bc2a3925d295216faa7fd4ff049e4ddaa7fc03302fa4dc2a7ec08b011a47a2a7dc253098653e614594f781de0272101c633040627caa7ac73b115d53ce861945500aa4f1aa78c3df12ed53be7b9807c91331e5c44c54eda2be4bf2890d1210c8553ae909922d25fe0e2c1c68b26a9d31e6c03744bb8976496a451c7471145036606c8a14a9cf148c78c4fcb9aee3f2c6e154e38b36538aa72cd131f9633ba19ac3351691538e2ce8d6ca91703c4387507b8a421c3a075c0f101d611a278cc1d30c4116b62d6847720f61c9c78c45ad88ee16b29e3c25304b2083a9acc345070a4f1ca458f9886c30d842dc9358a917522c9b15317850e4c5c41054e186de41841cf823d25ad537e1588334a9bb171c9228588a9b70aac49754d9870a0ec28e9c01d23a5535e3529044a9ab013c05154d385ce0bf2a44c6d10412401aa3dc5d307fa156aa2ed47b00654cde27894889f8b1d6430087829cc306eca2e42ed85da4cda491c217124535467e28d511cc13f167e2823504663f3a7e2cfc5046e3f9279cc1a30336069c79c54cb94de0aec5b34e6d846239b215ed4b3046e0af2a3ac5390ec2051c2c2517f8b920602023c04728e923ae29c88ea9ed714d431383df0c8611dc8bf48e78a6e239a2dec5bd06d13b0ea658f6b1d8553463818784a99f1b3c32e54cd81160aa459354cb831e3b0a75fc18f03123afa7c2c08301023e12a64c6ef09e21e0aa63c2a904c553163a582170d25455e27084329edf41841b791569e2f3f4c80682311fd53c36a4387828d631dbc3584f0b8ba6158a514ca290c313b5639f88829d8f3b1c0c681891da93b1e763818f1edd3b467688ea29e073c2c0c58f169da33c0c0c58f0c9d873b440c48ec29ed706347b554c3846a3b7aa60c2fb076d52ce01d94b2a97f00ec03854bd846a2e72a5dc02b081152e60f8825aa96f06e41af91b689d313a44af54b583d619d4114480b8bbe04042d18180857b202c15e54b3846e01baa58c7470e8a2eeaa57c0bb019e14a2a56c11502914d4e26f9352a94f006ca5354ab85ba0d52a54c1bb02fd529e01784088fc306743f08134a043077410e4fe79fce0c2c81042a583d60a9411354a589ce0f2421a54a3a34e5286171833700aa0bfa8fac43f23e95276243925ca93717242f685c0a5a70ab411645eb8bd64b4c2df5499a0d6187aa4ac5cb1c89524e0ea85ef2932187aa48c14702cd5216a1a8033024a0bfaa33c5cf0a3a1862769c3390eb63b4a6ffc33905c6519c6ff4ed385c646741c48ed3065d51b628e846aa8c704bc2af53278e6e1cc42c148f18de623c4321529d891616fa91ec68508cd) (ReplayFast.packedGroup 6 0x17c615f8e2108be007475187cb1d6a1f7c3e1808100123a740db81b91d363aac2f8830b0f811f2e3e581bf1d351f2e0dd8e9d03823aac00e8ea306161f2c3e0c7c10fb91f7e26e87df1d5d1f76755801d1d460afc71091491d42077422f80cd1c4a0884118865f1d4e1c348ba904f0d451f0e15f8e21003a3a8c0308199016a43143388e9b0f863ad40e081bb1d561f2c74e47c3857e3884aa58e9f003a3a8c2f892b103723aac2b58f748be3066491042bf803a3a8c03081991d6e17c475581b3037a06e40e08e9f1d363a749588eb501be02043e182bf1d5e1f7c3ee90c5119a3aa42b2924f08f23a9c7568293046a00f489b47dd9d6e17c475581c11d6a06f474d81b9256206cc74f80df0f860afc75787df1d3a020400e8ea300c206643d091731d421f7405a47df89b62e7475847dd803a3a8c06682970526449215fc5f11d5606e474e808103663a7c06f81c11d6a06f474d92b11d6e00747518199019a13742b982bf1c6251048628ea7052e1e847529173218e3a823e1c43708b2114c7568eaf007a39a415f45f19d6e00747518199019a0a6c3e18e9b036e06fc0d88e9d1d6a3a7c04080df0be23a9c3ef94e90fba46d2a74c01d1d4601840cc92e310923ac426e8eaf08a62e761e48a528fbf0e6c8ba45f18f863a6c0d88e9f01be06fc75a801d1d46066411a839d236a1f0c74d81b11d3e037c0db8e9d010206fc75a801d1d460a6c03081990fbe1f743f1913d10922e7426e865f0be23aba3e1c01d1d460c2c0cc87c30f9604e474e81bb254f15ac75a47c3803a3a8c185829b1d6e066406687c31056447c95382351d4e45d41cd837aa54f0074751830b1d6e06640668faf1c4a446c0708ea1224b3a9475390c784ee3cda5b6c7050a5928d68928074945700747518061033244dc0408e9d036e06e451541f183e2098a515d1891d5527de1858eaa8be3029c059801d1d46066406785d709b63ac41e494a5231206dc74e92e513ee1a9c75281e12a4d0dae07280e103ff3a7caa58e2083db06640de81b903823a6c95881ff1d69058e0de81b929d23a6a00ec01d2a8e07b200ec1632aee3a6c00e8199019a38842f880df06d604e486287a100ea01bc221803b1d6e3abc4c38ea08be3379c6f4913886d7388400e80cd0ad615b475a8eaf037606d474e8e9f1d6e037c4c39577224e00ec750416383da552c0b18315063e0dac9158a3486d7552c0b18e9b03da0c1c74f801d1d5e15b4a9187c30f8a20ac423836b1d6a160426e86091456546c576436b83da0c5418c83072a963a7c00e836b03d655e21b5c1bb1d3a3aac752836b069e46ec54d81c90be22a7a00ec01d1d3619c45b6401d803a2db251ad2a71d6d0076aae80bb019a08a4116801d00620c1c03d8eb72a963a7c84c92a708be3ab47578eb32a46431c51a4b6d819a3884aae92ed16d955e606691f1aaba08a220cc4191d592db675082371d6e47c47534a3b8ad22db451d5577860e07b606681ed044d47c606780bb019a1c0c33a920b0dde4be48f85575a9663a82ab9c2a501063a92ab8c6791d6d55be2b68e9aaadb13bc21a509385223a9caae9092aad706f40a4518d852a3a9c07e84e5231955a61528ea4aacf03e48d45563a45610baa97c2af14a613bc01580d2aa5b0d3c0ba51df8352017c18591df22a245543f4800f0441477e004800b23bd40861199020864f0c9c75551238ae645a2122c0f51c4200ec07e8eb301aa02ec05984d309aa135c7588eaf1d6a0f242bd934b294a10dc1228685060e54bc751821b224601ca849c0f51c4203e474f80fd1d66035405e90931d46558ca968228aacb449409c556381aa03d471080fd1d6603e474f90931d4602f4ab28eaf2ac608a2ab2c0f91d3e03d4710819d00ba03f475980d50882295c2b994bf1d6a1e7c14c952aaac7035407a8e2101fa3acc07c8e9f21263a8c018819d017e10bc21a84370aca07bca5f8eb50c1a1e6c43b85e4aa5b134c26a84d71d623abc75a81ef2949424e041819d052e08cc8498faf09ae54b2ab0c5651d3e0584306857b1d6a135c0d085e4a2f70a4413382bd22f6458aaa7c5650ae6553a074c1ab03423a6c74f815101d23882aafd54320be557633a8eb6aab715ec75a509589ae4252aabd5591d65555622b8eb6aa671a9c1315439801e0872953c4570cf24a9c21751e38032023405b8eb11d6e01ec22f8eb308ae2174757518f80ca03d40694f5d9d6a15a475a9533107a050c06a8415001a001c7548071063a0c6c3cf8ea31eba3aaa41cc0fd1d6603e474f80d5017e02ec756849b1766111c3cd87a51072217c1de84ff0b46181430586031d690d060cf829510910a66041829922a1050e0a183412117054c754432985260a5c753918f1d49050e0a3815123c63acc0a18eab06460ca48458eaf055e54fa845d22b2115478e0aa814700ce13542698eaf1d6202341e494a5217255543af868500ee50e21a0c14709a205a4190831706363aac0a18eb31d6e135475786732769050e74f81470286019c8f180b7017a03f407b8ea71c4205a41ce831d067a0d04751823515762ab42c98595156241ac55351e3828e050c03383070ce238840b4831d06420c5c75195571d5e48ac8f1955988a63adaaabc0a70166134422184d91d62023406982a905463a9475381e1046a086c8918074aaab134404684d509ae)) (q (ReplayFast.packedGroup 6 0x44cc1b68101005a3ad44138eb10b4a11d41a78ea50bc61ae4353873908fa0efc757857d2ad9209e74e87f7101b125424785cd0b811fde03086a70d761fae3fb8ea48f831fac75a84dd09b63abc758849faada1f0424f47eb8f8e3abc26a8eb30fd6136475847eb904e146c36c938e8f8f15ecab647898d0e044474e81a5015a3a8c0308081022a044c052802f016a1f1c75a878909aa134c7578eb10af61a04a524789805e044c08a81111d3a069404080a5015a3a8c0308687016a009c010801d09a2034c3e38eb5101a1fac1b6802d1d664ae48cf80f71d3e3a9c710839d046a0b0437887891d5e136475888270cbe1f9c75286bb0bc5209e37787cf8d6e1dec39c47c789ae137475787898d02555c4ec46878042009c00e80d501c6034c2728eb28cff1a9c75285e386ca098a056d5470159177e33f86870e71058e23e834b2a6502b60168226814b029414780ab805a47c2052c0a5051e0404017801b0042009c016801d1d460a6c14982971d563a9c75280ab231e3884056834b26d20d7c74e816304ba38d41628ea10f021bbc75a83290a92125475891730f8e11d2194c66d1d6d058e751829b1d5645a475182971d4a1aec75886a705363aac056835f1d3a0d2c1498ea7003a009c14780ab231e38840108f3d1d3e0ca475980b3015e0404017860b0b4a11d43e487cf0f3e2134416847d0bbe001c1df85651d5e4d2c21b8144815b3a8c1498ea7003a009c14780ab231e388414d8eab00423cf474f80d306523acc14b8ea501660294017802d04c6436c35c82c907320bbca1b878110161b9475a81152ada3a6c4748eae81573a8c2758eb109de3abc1df84f11d6a00841948eb3052e3a941498ea705363aac05980af015a02ac1478101005a1b9c12e826304ee0d2c1af8ea11d3a07742d284750f921f3c3c4882d0076178c710860b02c50ca600e84e50651202e3be86b90e711f0627586b725c9177627387c10bba38823f0c1ab03423a6c8458e9e8bbb181c26b80e317661e6c3d2887710be237c24b85870b4617723eec05d09ae038c88c8bb28f971a7475b437b9d3e067418380d5016e3a9c156801d00da03fc75483191d5646341ce837b1d6e209c33a879f25da55d23e1c1a90f3e017c07182991d4a1e6c004884905363a8c2fcd55d25f100460d4805f01c612642f8879b0f3e20f43de8139026a159400895251d5e135445f82990cbe54da2f8c0e3256912660d48007000600ec09a8ea10f8a4bd4423865f117e1a1475743bb8f3a493c22984591d563abc756829b0776126475281e10f0e040415184991d4a493c755879b0fea007479b826522c6091c281c34b099305fc74e4499853a431a1dec4ef003a0a8c8c78019119e3ada1a0c08509ae038caa58e9f00ca00742b58f751d560d0475380f52a5e3ada1a0c56b00c202140d084d70c1a038c00e82930f6e3d0c3d8882d10163a7215fd54b1d3e03f400e806523c60a8c89541ff8462550475041bf85323a920a2c0df00e1039675b80f709c6552c74f8065003a039475391e3241d039622d914901ee138c0a28eaf00ca0074756843b01ca3ac404680d305623a8415682a91d463a941428231037d07b6264841481cb05147578ead087652d4aa58e9f01ca021426c8ea902aa3a6c0ce856d1fd506fe1338a6c828b051400f8eb7214e06c600f88cf1d4e52d4aa58e9f01ca0f24758808507823ab41e5802f003a3acc263849909a6183422284ff1346216442b884b10920d041de819d03363aac2d18e9b1d3a47ac2bd814924aa514a0a2d53b288500760a28e21003a10dc15f8eb30176544c2228eac828b007415f844b1d65007600e8ea3057e3acc0a284d71d6a070475581bf1d360c2c0da8e9f03764ac40f68eaf09a63ac41e480e30c1a48fc3f087c50f86217c3788503092e494c2c386d70bf255b20a2c2bf1d6606640a28eab037a06e40e08e9b25623ad42b581370f8a20b47ac4145857e3acc071814503fe06c474f801d1d4601840cc829b016a1f8c2f88e9b037e3ad430590950de2072c3e1c0bb019a0e6c1ce82d71d4d17c600e8ea300c20afc75980e303fe066414d91510fd20c2c110800f227d07fe15f8eb301c60074751808101563a740db81b903763a6c7558eb50ad6477a0d8c2bf1d66038c00e8ea3033206c40d781b31d363a749588eab01020a6c185913e81c7038c07381fe82c7552c74f41458cbe07b475781631c425554aa58e9f03da3abc15f8eb3003a3a8c067842f08664a241e083cb0aca3ac426380850936051474d8f751d5606e40e08e9d0b8e3ad42d28cda82c717c400e8ea30536086410a8eab146a058a2f8c65f03da3abc06785f10f833ab490c8eb68be30afc759801d1d4601840cc803d176628ac3cd82170f7a212404080091d3a04d40db8e9a8b43182c2f24501887247ca0f6c2bf1d6613540f68e9b036e3a740408199003a3a8c03081b11d3e039c0de8eab053602d443c81bf1d6a15a47ac41ed857e3acc26a801d1d4615b40f68e9f2a9606bc0d98e211d3a3aac07188da83db15b415f8eb3087e135400e8ea300c206646f480e70c1a07b43e287bf108e217c43584150a0216840069151052653d215fc2bf1d6d07b600e8ea32a4607b44fb42bf857e3884aa58e9f003a3a8c3e08ea7052603942f847c188be033c05d80cd0e1a0b542969071295d) (q (ReplayFast.packedGroup 6 0x17c75992b923563a7c3d38ea680bf017c1948e9e80bf0c24757843f02223ad4055954b1c4202b474d80a500be092c186822f02ea11d48e640ab81563a8c0888eb50042009c1948e9f2a964cdc71082351d4d0ca6186817502223ad4117824b015a3a6c0528101033a1ec2186c30d049602ac75180ad1d36029408082af05523aac75281a90616466a186c36b05463a9a125c3091d5e02b4ab740ab855a02aa117c021004e007406a80e301a6138c759411182223a9c0568e9b03560c247578573014a040415186870f6205d605a8e9d005e00b404180851d4a05d4758411186d602d474e802f005a044404180851d4a3ac4154817589d61aec131817d092904460568e9b014a06ac1848eaf0ae604043d840b5816a044475180ad1d36068c04083091d5e02940808021004e0074151868702ea034c07e8eb309aa510489f830d1d6905d60568e9b034602041848eaf00be029426884eb09e213943db8eb11d6a3acc4238174816b02b474d81a301020c24757805f014a3a9c1b5822f0f6e211c05a84eb09e213947588eb51d6605d61df8573087e105205acea706d602b474d81a3014a020402f822f0f6e20b43d7913d02223a8c0ba8ea906163aac18380b50f023ad41948ea502223a8c0f083091d5e02b474d857303460294017801d0bce17942d185a51d62125424686a70d66092c1a5839907523a7c3bc860b09563aca194c3091d5e02b474d8ea702ea0444751830b1d561e0475a857306d6068c052808100be08bc3db882d005e179c2d185a51d621aec24a422f815a3a6c0888ea302ea0c2c75583091d5e13748b441759d4e02d40888ea306123abc0568e9b0042009c00e81751d5608bc26884d52a7e034c95c8e21118e3a7a117cea702ea3aac1b580ad1d36068c04083091d5e0294080912322a905d605a836b02223a8c19483091d5e02b474d8021004e007426884d501a63acc07b92b91c42394c74f40b586d6044475180ad1d36068c1848eaf014a040401780d1055e0aa47558ea506160d3c05a832902ea13642d18eb10dd21252088c02d2aba04441b584b91d4d0446aae822f005a0444194422f86123abc0568e9b0042009c016801d09a2137426a8eb51d660ab4593919f045e034c07b837b1c4111f6aa1822686530c2475780ad1d3602040d18101014a15b48aa4309aa760c22186c30b2a550c26017830d085e555c0568e9b06523ad41848475835254aa184c02f061a10d405683091c42038c2b28e9b020204dc86287a117663ab41bccec31d6d0c26017830d06110ca6071802f061a10bc0568e9b0356135c19495551c410ca6017830d085e10dc21a8565015a3a6c0528101026e1ec4862800113210c360568e9b014a040426884ed09ce138475a8eb11d6606ac04280e30f6202b474d84ed254d091e1b58bb31d5a045652f8eb682230c1c11540b58f9a20ac3fe87c90fd20784185824704360acc8dd40ad814a040401781110226045474e8081015a02d415182af05520ab47538eab1d4a3a8c1b5834f00c20c341948eaf0f8e3ad424f8eb108ea136c8964329815a0a8c75382ad1d460ca40888e9d055e3aac1548ea5069e0dac05a80a51d520554710953102a601d474f879b073a20941bc4329846a19c4710430d822a044c1944309aaaa10ba0b1c005226d02d605680bd02223a740108027034e0694a9e8eb4815b0c340138021003a058c06980d506123aac0568ea300c2044474e8081022a044c0528101005e00b43be87810e723ad40d385e31d62136c97185a5016a1ed43db8809226621e488f884d08ea179c1a5856508fa098c75286112236197c18386ef07321bc41cd82c705823a9a23ec6a70c6a11f4ab683bf1d5d0c36013802102c60c2475580ad1d46044474e8081022a044c052802f1d6e0c347578677089e114c22b8ead1d66388411a8ea71e7a3a7c0cd87dd22d10c3601381631d6e008400e80d306123aac1868ea502260454336802f005a1df4405873904ba1bbc31f82cd0d9a192c146430d805e0444089811502c6009c010801d01a602b47518eb70cda1f0406a83091d56018474e8081014a04043be87390f023ad40d380b50f6e44cc43c884d061a3ac42f1c6b71019169e18d8ea8861b069c6f38de9077e169423a847d06a21aa48cc85e682c70c2475580ad1d4601840888e9d0102029408080271bce37a405f84d10d0e058c75284ef1d5e46e427884eb1d663ad475881a7087e0efc05a91512266453c23a830d13a20d443308663232d058ea9c84d1015a3a8c03081111d3a020405280b50f6e44cc4268162861b134421f841682c71344080802d09de13c42758eaf1d6a3ac42d28475077e058a184c0ad1d4601840888e9d0102044c0528101005a0db40d286870f1244cc18484d109de13c427587b71d5e3ad4758884d0b4a11d41df834f0cfe11f2184c11502260ca40138021003a034c3c491330d0e044474e81a506da02b4751811502260404017802d0f82209c1848eb10fee178c85b8ea50b4654b2184c02f104e1a1c0888e9d034a02b47518113022a009c010801d01a61f043c4882922660db4080802d1bce1ae42f18ea50ef60d3c7a3873902ea0c3418486230b4d1ae603086a70ef61ce435c87ea904f1a1c0888e9d010202940d280ad1d4601840178113022a009c010801d01a61f043db884d0f12) (ReplayFast.packedGroup 6 0x54cab040ad853e3a9404580a7034e3abc03581ed01d23a8c14980e31c420dac02e801d078202b48a880851d62139c76240ad853e3a9404581a71d5e01ac00e8ec503fe069c75784e71d62021415f84310cbe02b215fc56503da03a4751829306d6038c710805d014e069c75784e71d6202143db882d00263acc27682be853f004c75980a7034e3abc0f680e91d460a4c0718e21046a0dac02e80830c22454432f879f02c63ab41e089d903ff038c71081ed01d23a8c21b80e482c700f4223954c815b029c0f680e91d460a4c0718e21046a0dac02e8163213d029e05380ad1d65029e14f8eb503da03a4751829306d6038c710823503fe029c75581a71d5e01ac2698eb1011a42d2056c29f1d6a07b40748ea305260dac0718e21046a07fc0538eab034e3abc03580ad21690a7e0f680e91d460a4c1b580e31c4208d40ff80a71d56069c757806b003a135c26d8eb31d620abc8a341ff834e3abc02f801d028605242bd8eb509ae0c220d3c309082207b40748ea30526038c710823506d600740ff844109aa069c752808b0552034c0338e9b053e2384160429f83520ca475541a781d23a8c0718e2103da08d420881ff053e3aac157831906523a6c90b80891d3a069c8b44329835645a2193c5b503010c660748ea3010613540718e21088207b4149823506d60b0602e82c0853f03a4751808309aa038c710844103da0a4c11a836b00ba0a7c160c84905810a7e0d4829e81d30ab4074430d85ea47d2074c0e90613004c75942c18f3601d2074ceb70cea0b0475781ed003a08a40748a08858319e400e84ef141107b67548ea71d6e0d0c0f642bf9eb23ad215ec52902ea429214fd5391d35092e14c87e907c1091e3818eb683db1c0ca1140e381c63ada0d8d55b1d35038e0098eb30ce23a6c0718eaf08ae19cc5299289006206c4758928d1d6a0d0475140e3848e3a9ca5a80131d66038caa58e9f0ce23a6c006c4d5033a10fc2b681ed001a3faa0f6c43f03d9091eaa58e9f23c6004c759954b1d3e00741de82471d5e2174758424789d60a8c8c741ed833a15b40f6422f89aa10e48e041ff9d5e3a8c149806301c6134427584f11d623ad404283bf087e07fc8a8914f0ad210520ffc1a11d3e552c2b48e2113a2211c3d2807481d30ac42758eb109e23ad421f83bf010a076c03180e309a2017c00e8de71bd208440f181eb1d423a94148826701d21ed48a887070ffa453c9548415082e1aa4aa785710ade15cc45a8e9b069a0c9a0f7c01d09da07bc14f819b141107be2768ea703fe10d42b2857b03de3a6c123879b0f7a08ac1148307055604e40d48eaa83ff00c4a18419b9cee03f475980119d520c1c18e83191d3600447554073807603540a280731d3e08dc07c8ea681cb08d41b5879f00e9037e1e08378815754ac053ce9b03524622030c62f0cb5004e0728eb70ce63abc32f806101ee388406f8ea709ca3aa411780ab1d4608d41498e9f06d613cc6f38de9057e01d400987a3014e203c1608eb5073a54aa072c06101ee388406f8ea71d6e13943808ea9045e02ac75182351d3e0dac2798de71bd20afc03a87a3101e039422984591d5e3ab41258eab0f023ad405381a10c1228ea072c3470d4502ae05e8675045a0c741bd8e9a80c3139475b801d057a3adc75480df1d4e07fc0728e21052601841178e9f06d61c0427284f3003a379c6f482bf00ea1e843d187e3101e02ac22c8ead007a0c241258eab1e02034c186808903363a72186c4e5003a034c26f80ad226d0b066fc82c08613379c6f482af1d56092e6fc88dc81570dac272801d0a5a23d4a19860501a60abc755819f01550396853845f2132007c0aa8ead14a63a6c0728eaf0b0210ec2b68ac083ff139400e824b1d4608d40ff8e20845f139400e954b01f638841178235057b3a8c125c2ad0cea2822117c0fb06d61c04272824b06123a943cd87f5057a3a8c156822e8613552c71084e500ea0afe22484431d5a3abc3399218857b007489787e72236197c0a98e9b06163aac15783a90dde1a9c5fd424baa96388407d870109ca007404582a9299a46a403580951d363abc2b68075232a274475887850d76197c9a98418845f00740348675140a4bb43778ea51d421a9c95441cb87823b0a06fceb70e02139407e82a301be072c294817501fa45120e5c6751d460afc710865f086e1164756803d1d523cac9278e9f1d56051414d879b077644bc8108ea081bf0a8c07e8eb70e02139400e924b14123a8c7548f2b249e3a7c75582d5033e0a6c363877902ea10dc22f84591c423ab406f803d00e20eec750828b0466450c033918882eb14a42e8852c82230a7c23e40b583424b8a055c39d0395029e26e8eaf08a61f7a052ce9f1c4202940558ea70e0a54ac0358eaf09b23ac405380b300d23a8c06480b909a20c2c8658ea105aa0a043bc908f095614aa052c0ad003a0294151919e815b017c0148019005602347588eb709b23abc339845313b502ae03480ab1d45029674f8e211d4e0294268801d01a602ac751878106f63aac1ce8e21014a029c0598e911d6e3a8433a82bd20be554a055ce532a55029615682af1d46394c755405f805e0c2475780b51d3a045c08c805f09a2137426c8eb51d6216ec3e7849480bf02d474e80ad1d3602940808021004e00740888eb504960c340ba84f101a6)))) (q (q (ReplayFast.packedGroup 6 0x20c0408844801300d474d80a701f23a7c0ce80fd1d6603540718e2100ba212406f4007801600d474d80a701aa02fc0718e2100ba08d41198ea71d6e3a8475480fd01f20e9c7598e9f033a002442491510f36453c5d9800f1d5a001c001913f0f62085c2b288bf1d5e0f048f04009806a3a6c05380f91d3e0674041808125420022007c0a701aa038c95a8e20801700d474d80a701aa02fc0718e2100ba3aac0d4800b1d4e03f475980111d460c2c8658eb7001e3a82008c00b1d4e004475580e31c42444c750803b014e00d474d80fd1d6606a406a805d054a3a9414c879f0be1002e00880e31c42002c11b8235016a3a840f18ea28017029c06a80e31c4200d474d8eab0352002c7d78ea2801700440718e21001600ec75080ad83c6029c039c0bd044d002e01a8e9b1d5606a40718e2100ba029c06a800b226d00f60718e21007a02b2005c0111d5600d474d80a7017a020c000800b1d4a01cc75081e5016a02b43cd912f01b63a4475140db8616086a05ac0a7017a038c7108235044e3a8a056c0a701aa038c0378e2080e7004401a8e9b1d56038c710823700e63a8c18588ee80e755cc008ceab00e63a8c00880830bf23a92008c307006a3a6c0d480a701aa02f40718e2100ba21248a8879b229e1efc05a8011015a3a9c7568163046e3adc750898725da3abc32f822e816b00d474d80a701aa038c710805d00be007475992b901fa3a7c75391310a06036a056c0351d3606a40718e2100ba029c06a88490f3602fc05c80b700be13cc0088ea701fe3aa418a831f00fe3a84aa881151d5d01fe0f191f48023038c0088e2080e70c1c01a8e9b1d5606a405380d5017e038c710805d1f5e432c11a8ea11d6e3a9c07e8eb3001f00244249151227e1e6c3f48003001e2ecc03882211d5a110432f92191d5d002605380fd1d6600d474d80d501c6388404180091d4a04d46fd90c51d5a1e845d9403580fe3a8c03980e5006a029c05680f91d3e03540718e2100ba050c1198ea11d520c6c755819f053621240418ea5259a05141cd80b481cb029c05680fd1d66039426a84d72ab63aba0a2c07f1d46038c710814304663a8475b80ad04ee1c0c169414380fe3a8c0398307006a209405380ad01f23a7c0a1834b0b4e3aac0cf829b06f9050e03f8ea3006a44bc039830722363a9443b80a7015a03e474f80fd1d6603942b280d501c638849668ea103ba432c7128245015e3aac3c085a11d6902d603f8ea300e60c1c01a8825014e02b407c8e9f06960dfc755819f06ed01feaa38073815a039405380e31c4201fc751819b0eba01ca03fc0a7015a03e474f80e502863abc2bd8eb5034203f475984d70c1a038c710844b1c7a00d406a805d016a01fc2128ac5177e26d40a2407f9602300c03f81458426212205ac0a7015a03e474f80fd1d6603940a18eaf0c1a15ec71e8eb5006a159406a80e31c42017432f85dd1d6202d410a82191511050e01a883d014e02b407c80fd1d6603942b280d501c6388422084d513a2106c758865f1d6e534475282970f5a54a40b44073806a20f405380ad01fa3acc0728565017a038c710819b2226197c750892f22b615dc0ed8eaf048a4ada01ac0e5014e038c71080ad006a3a8c0cd875d0f3603f475980d5017202dc02f844b00e62ecc7508ead2226078c19291f4806b21a43cd80a7015a03e474f80fd1d6603942b280d501c638840a182331d6e3a84754844b0c1a05145d9859f006a3ab42a68dfb0ca63a948d182971d5e1354a9487ac8287029c05680fd1d6603a606a80e3239e3882056c01301c602b405340e580be00740a492af034e3a9c0748eaf00be00740a48143060e029c06a80e31c42017410882350526004c75980ff0882054c03a80e50f3644bc7ae821b00161e043ad91511d563a240d284c8834f017c00e8149034e169c75541a7814e03e474f80fd1d6603a4757805f003a05240a1830701aa038c710805d033e069c751829b21963a840d6865f1d6e1c0c0d88ead10722ecc758879f0f0a06fa0d8c65320d21f2a0d6c0a701aa038c710829b21963a8407c8e9f033e01747278ead1d6e37ec1258ea4834f017c00e9547029103a602f801d0292050c18380a701aa02fc0718e2101d23acc95c80fd1d3e05a4753831d06360c8418b8ea31d564ed411a8293033e197c10f40e980be00740a480a7017e038c0748ea701f205a419083172a764ed20d1c5930b32327a074c0e309e6029c15880ada11603fa053c1a71d5e02b405384ed0fc23ad2053c1a71d5e02b40538e9b03523aac0d18e9d011201ac0d590b51d69029e05381a71d5e01ac0f680e91d46038c710823500be00740a48307035a1e6c897911b1d4a022c76241ad814e004c75981a71d5e038c71081ed01d23a8c11a836b02c601d47568437078210b2053c0131d66069c757806b01c638840f680e91d4608d41b5801d035a3aac9598ea5014e197c3f3912f01bf1e6c8e740a7835a3aac05680a706523a6a053c56500263acc05381a71d5e03a475181ed06d6038c710857b1d6a112c30385dd01ca3ac442d84ff01be126a0d6c0ad034e3abc0d481ad036102b60098eb3014e069c757806b03da03a4751829301c6388411a836b003a0a7c75280ad1d5a00f422381631bee1c2c3cd80850016197c89788771d62529410d84e725663aac1858ea91d36) (ReplayFast.packedGroup 6 0x1912109c6af0cb107fe3638253051507ee27d86f283df45fc3bc41ed8d9641ba0f5c20d24dd077e0ef8fa31fb6182c7ec41df83be07ac1198fa90c163fea0f5ce570c163a620efcbd51ff107763b282bb0471076e36682cb0e1d06fea1a830283633c5432c41ad87fe282a0d4c72120f1069e316868d27210686a50917c833f0b8c19c89d4833714e450694750ab604b4093842905d9058e19c921c828b01540258164822b00cc092896e81cb0b8c19c910881bf4094802834f1f25036e2128b9e81ab0b8c0a383392212275434290b50b0102d606a80db0db602d406f81150e8e2fd41c48cb701ca1d1c5fa8389196e0db40a1d3cf0de9045606a80db0db602d406f874717ea1d146c186eb0dda1c6439d8fc5115e1d0408a8b7102720adc65b411595ea0aec08a8cb682730b8c8be833707620ecc97b832c822b286402d80d305920cdc1d840e585762bd206fc6eb0dda1d1c06f80e5129625249f18bbd0bde484c2128581037a045490b40e58dda1bac06f87190e7603942f79213072e04e44d789b101a6074c764861e8273109451b40e58dda1bac06f80e50e8a361c39d950111561bd415d8aea81cb1d143a3813917ce28045018cab071225ac2fa80d301ca075c1d941398e8e17bc90992bb0272252c5de8bab071a2f4ca4c4139a42617bc4b58397131e32340698115a0d604460e9861e81d313cc30f40df81be17442e787190e7637e427c859b1a6103963a28747066e2f9a071c2b7291a4ebc37a40df8e321cec76486eb0dda1d1430c85ef0bea28045018f1901a5036e06a87450e861d1c5fc8da51b0a36cc4a392131aca0abc06d86ef01be051c8ec40db8e861d1c5fc87451b0a17bc92c8c6724260e5c157836d128e359450f8a230e3e1cec37085b10a4625d45ba82cd01b6037e2cd8d0a81b71b343878a1f0d2e187c6d6925f1cf248a206ac7450e861d1c38c873b0dca1b646da8bf91b4a36142f7921312d60db465d888310620e7c3a182bb15f102d60908da881632e345bf84fb16b500160028eed1dae099c77340af85960ec2056cdeb1bda44e2055c62511e102a623b84a111cd029e37094e701a501fe034807e814b03f4850408387de100c2ac942e80eb0fc4785406f87ee157c399927080bf1b4432d403d8d8e094c35f403b82624cd49374035890e484200ec20702620c0a009c09b017a03c4297825c80231dc4007c73f2821002e31487fe80130abc96a4005800a3ffc1358fce800b09b41348fc88007131c36990cf0b9a133a000c005060e002475180351d360004053800322263a8484995688007038c001800b014d00160718003014e0014005c01301fd00160048ea3000200d474d80a700163aac0028ea521263a840f18110800b002c75580091d46001401a8e9b01c6388405380d500be07ac96c8e9d224e00ec750913504ee290a005c0a701fa3acc0048ea3000a00d474d80e31c42000405980af01aa1264037879b0f863df2004cea90016038c71080a701aa002475091730f3a1f94000829b1d560a4c75383a705a609940fd400b80020a4c1238ea68013000414d8eab05263a9c1d382971d4a029c05e827703ca0b4c003c6d904b9000e00080a701f23a9c14a8eab05223a94149955f1d45000601a80a701aa038c7108001000a000c95c84d7001e3ad40558ea2800b01d475380e31c4208d40028ea2800700040718075014e03fc0048eb11d3e002c75780351d3638840038ea300061e6c3de912f2ab242e494485650cbe50e44664009806a3a6c07184db0011000e74f80071d4600d474d80e31c4201d405380ff1d4e00040058eaf01aa01bc01e955900063ab422684790cbe1594a5e90c51199001e00880a7017a55140718e2100ea3a9c00880a701aa02f400e94b30f361e8c3fa880f01063a9443d80071d55020e008800100163abcab8905e800b01d475380e31c420014a9a4075806a029c07180f902c10046000800b1d5e02c401a8e9b014e035405f80e31c420c1c0088ea300ea134c75883c91d6e19cc76184351d5a1594ab28bb280eb00d474d80a701c6388475992b901fa3a7c4638ea680230c1c0058eaf016200d474d80a701aa038c71080051d42003c75980fd1d4e52cc3cd87bd027215948c88eb6801f002c75780e31c42135c75a868503dd002e01a8e9b014e038c26a84dd1d664ae4004c0a51d6900160f180a7017a47c2000c00b00023a8c0029543006a3a6c05380d5017a038c710822d222a3a8411b8ea71d6e03f407c86791d663a7c757956f14ad00160088004800f077c8bd4005801600047518005006a3a6c05380d501c6388402e9137000600ec89f8ea1060e02b2002c05f003a020c04280811d4a3ac474e81eb06be0b647dc910d0d8e16dc3bc4001801600d474d80a701aa038c710805d1bce37a400780010f3601d474f819d109202047874001800e029c06a80e31c4201bc0048001000901d61d48ea8801f001c00580351d36003c1948004802300d474d81ab1d6a1e040054009814e00d474d819d1d3e03a495c400580123a9c00380351d36029c06a80bf01c6388402e884922a244dc718879b0fd200142b28075043a10dc209865f08663aba007c0351d36029c06a80e31c42020c04080a91d4a3a7432787ec8013001c00580351d36029c06a80e31c4203e474f819d0fda3aa418383a70012)) (q (ReplayFast.packedGroup 6 0x2a24549859915050de61d88bd3076d0cde4b58389066e0de2105c6d10d2e082c8fd89168323241c0c84215856607e410a449b8a6e05cc24d47fd8eb617b43c147f7a8f61ccc4f947f5a10611dc9df47ed9cde1fae1f986a2877f0efc1d047e982e61f3a3f3c1730f451f9639e83248fc728f4a6247e18f461f7e4c594c48fbb06140c19183023200bc067842f0b11182639e93d484db05cc3b980110c1209b23e7c36f10321e8a3e5c5390f951f361e089d88f97156ca3a88eb0782510a3e4c759089e1e0a0d9c1b31f8903ce07987b28f8f0064a5d47c38d1a401a3e0c1c322e11efe3ac85ef0f064bfc3dec1b306311ede1b787ae8f6b0dbc451420b841619523d8d4432001082e357820b0cb91ebe0b985350f4f43bca5547a58b3230823d1c36f29551e86a8b90e102fd1e7e40d94aa8f3315042fb8e450eb228923c4c7830ed706e418c47699f1a373a394ca4b0b7d07c6398873703e1044e089956a86a70d4c2e2470b822e0612054c5d909ee02a2096c5d909f602a2093c127025a00ca2b7c5cb0add14be07d852e801b039c0064483890652a2383d1c726b108de11b8e6c8bd717242f544df81fa137a378c51f0221140626a85008d77181405a46b98da643ca18ec6c906391aa613d90fc8d4f174c9f5416d8ba205b2251c5cb094506de361920c830f06dc0c344bb81e212ea343c2e327510d9e1c883668cff019454746798ede227a262c5cd098919de716944a8ce31afc2778ec48cd703b492d466781da0272147c05521fd08a61158229060e0a3c89f46638ba21882193c1bb02160c9a330c72f1cd5193e3278443087e10ec743464f8c9e11242228e8e8c9f40f42258e828c73173c30c462ba2ba1922308c73d2a1d182e3b990268bf304bc50645f18ba642922f3c73d2509178e39e82bb2689129e1ea84a68bbb1d643c193030afe0e2c9e045bb8e96248a2dbc6c90d2e41ea2dac80504e916a623591c908d1169e09683f90abd168673d93292281167ea5691ef0ab915ee1f3855a85d71d6c9a482eb071e461a2b8c62d13e515be8e293530945156631293c88a5f13940044503842e3fda27fc53b266a474227aca290a521862276c62108b6058226fc4e516d9136e37380d289af024c839827489a71cf439f8cee89a30fcc93842ab854a08b41558362899f09640fa44c98d92195a25cc33b243912862798854893f0d143b540618d861cdc29e853f210a01842ab8302893711dc43986aa893305cca554139871204e223dc3790f050efe87c830e877737fc90e43879dc20efc2cc83bb16be0e1c23d447d870a0de49ab447b8ee253d2227c36d29550eee1df8599089e2cf45ae875907762d2439d83870de217dc723902926ae1e0c21182af16621bbc3b9842d1e0a2d62227c3bf0b320e1c2278b1d08eb1d1c960444f877e16645ae841f16be1dc41df873b089d0efe302838716d2162c5b783bf168211d437886050ee21dbc5bd8b8b085a02c423cc1c9232511d65b48605077e2d0439f844f870e0fc221cc0b10df5107e2fb876887e34a14441860d263d0efe3028e7116d2162c5b783bf068624cc49886f10eb21a7484483f10afe160c3c18423083e113c0a082af0dde421420ac6c300c10fc63c08378877f18141c38b691ce21a345c183430e7e0efc0fb86f51156221c51c86e517150efe8618b39064a39f21c3c60507e216642c58ee1126224cc5b7843916820efc595819f22fa467407282e303420e1c09292ed03c64f7401943bf9dc2181421c8b4106860fc42cc83bb1dc2181421c8b411ce216647708a7b0b162dbc39f82b10eb2536459c8773082a2e1c3468425170622f444586e5171628e40fb8305077e0edc0ab8d42882b3b842cc82b129b22ce453d82170e961dcc2cc858b16de1cfc45e88d7112e1e5443a84750e4e18a43158df90cd607ec27a860708221054723883f16f6212c23d85a888eb1cfc45e8897279111363b982dd116d10e61f885991dc20aec53d442d8bee15044964419915a22549e443f185621bc4a658b3d01221bc41f8869d16d22d8c3a1876511822044464889716ba29bc48f89210686422420b8b1d042e19ac33384110e520c4c09990cc882f37fc8be43f1923e24841a186eb07c30edc1d881d1290d0efe1a1831f060a45f439b94db0b0a052c1d743bda22a0ec21ddc6050b3a10dc7708e70874f00d4399949c874749cc67a83db1a690e7631287490e55004e31780350d9e01844a981e500a209ec009437fa90e3f142d8437d8cea4b4a1bdc3f3299d0de61d9933707610dde0358e5a86a705fc0c281bb0b7d0d061a0835315ad0dae915842c86a72b441a083d9158d0d3e02b91ec868338bc568432981da0282192c77311050c8626785cd092a131a18fc34305f90c7634b865686371d5c3c14319a23a1e0a18bc1b303b202f41cc4315816e03040ec430984824dca176c8bb0e42190a16cc3df2771043e08791bc8583248c44c93c8857f1ab440f8352853f0b8c956863885331abc149c20900bd09b6483910684d70824a17426982160602125c04f24fd091e076804f0139091610b8ed8847308f4144422f8412020e3bb808325020c0a113c5490a8e4212110c36f20c21e641d1421f80620876154825a8437086c10e8e4d04663e9210ec2370462392a10dcfa11c9208d47cf4219805a006c1074215a7a6) (q (ReplayFast.packedGroup 6 0x1e1e39e890888fb0e149b7847c8edb1d143a389448dbf1ddc15446a7a90e11ea21ec6a71d2e10f482644518a6e2fca21bcb0716262bcc5678afd01522b72153c7350e621cdc9d8868881bf1a943444025a1ea1cd43988737025e0d0c880926b21ee157c2ae87770ba60d24012808b016e030c0b7807d054e24bc307816524821a2422887b2804b04bc93590f50e6e157c02c855d0ba60d0c87b82e924f20614012873124f61db421b910b00660fbc36f80de8cd7016491a42a98d7e0aa4a5c40df8eee016410786a501be402437383e081bf19ac1d892cd01bd19ae0f882a721360eac0b442a7876e19ac14441f1854e07c236fc059041e3bfc057852f1dfe19ac36f4025825e0d0c88090f70996009450791f8804b43d439b812f004a157a353ce3b2a2a3a4a012c787068643dc0979101099643d4398927b24d60ba439b876d00b21e443cd802507ce1a9c3ce8c3f188e13dc3d280388dbf0b2c36681db05121b7c35047a58a4a3bfc29780ae8f3b0d0c87b812f24d61db488090f50e6e1cc417484cb00b21e443cd83e704120f540fb879d17224f6461b479d8b3a1e1a3c8c12f24d601643c3834321ee440426590f50e620ba439b876d0f221e6c87a873124f60d0c87b83e707de30dc2ce8c7a8f3700cc33f806702c91e46097926b0eda01648c247878eda1e1c1ea812f24d607dc1a190f721ea0ba402d91010996016401983ef18de1cc493d8c770c92222c4648f6717311e1e87a873728c510de2d3948507ce10da3b6c2e721e91d7e45486f48c6718cc0f186568cfb0dbc491931125f919de5ae8b6b0b1e2d822abc977250e501a059c0891f99017639b8302809b201ca32404180ba39c2006c00d009601ec05e92ed0cfa19d40f1804d01e60102031ccb50b1a32a2020c75f01ee02dc03282e30672018c39c876d20ca356c30f87810cee0534880400d801a078c33a9430801b003409981e30082155c00681330cee0894059812502b601e40ab8065071e0e5c0bf8787010e3e4c7db818b1de51e1e37580d28e173eac776818b1f111a0e43e86688cbf1d842c290010e6e018a280c2b305762e3226cc73d0e7e35da1c4c6cd23650ab62e78562852341942b04063a73e5172006c1e3001a05340aa82ff05c64e2a006c1e3001a010673a94450eb6151a006c00d0a02197c03c804b00ca1a14156868308c23a4427282e30672151c17f8157008224548d287770a561e0430d40418d06151c3428461055a469c020838920f9010623084e500820e5c069404184ca02240458087011a3cd47ad8f4b1d7a3d847b18f450f023ce403184d90522010233bc75f0a8d197e0f186db2861140633a8e750eb614040f18675288a39d42a3c2e32295140633a8e75029a25ba259c537194110de832946288371ce4183c549060d0f3e798854323610c1e2a380328453307466a836f190906761e792ac826b1d14766400d88ba0032080c58f0b322bb2073cb1514f60adc55d40b3855a25bc748400d83c64e2c4b7845b001a056c81a400d801a042c01780270a0219dc2ab8451086e01940598f9703163bf482c8790816704040ce8307026a1f1442380e70216078c26a80b30cbe106a059d2f91f0a08a2006c06503c6442c33b8557060e1404228845b086e1c2c25980c325da197c006904d20a213643cd400d8166056c33b850108a2003481840b381864bb432f8087011219dc2ab83070a02114421b80b30f0e1e6e20d8843218a548a20dc56d08351e1e77e818b1f2d1c2e2ab81e30ebe50c233bc14d05f63d522abc1e3271514060ab815b1f6d12ce17c91f4836b18840da86188887155c85943e38c523da21dcc78312f2186a1aed21b08c50a5e3b88908852b130492d403d89d600f2124d0670e71090e6d184131bb907f66b88dcf1b46162c6c041e183c20a5c12441e78ae619da0d2c2530ff505460498ada824705f408bc54902350376280925701b904160458efa81c306e41ae9516810329dc53783dd14d901ce3d890ae80e339c4404805d8b3616645a7404d80e601ea021c341205900fe026840c80733c8ca2a8117248a3e441828039201609fc038403985fe0c140f3811728aa44040b792451f22019c791805d204602041039115286a3fa41dc80e11e4600fc01c80431de239fc81583e325be0f9403d40e1820a0634778827b20061e1c3ce914d1cfe090c0a88fb28103045c1828f2328aa49140408f9080bb0c147919455022e49147c8805d01031e94038c18d1de1017617f83052202515408b8f230886081c9228f9102de017473f815103123eca02ec1a5052a0414040805d007203840c480711f661e6c3ce88490f720634778812301da40ac96f8377096640bc26c9032822f3c8c7a8811703fa0c1208bcef11e461c2ca2a818d1f2248dc08b82fe8f4b01441f1809a8e173c8c7a88fb3060a063c0fe8ef0898b1e9461243e381da3ecc05d8f2305fe490c0c48f908507545c38580c70b9a120ca1a424380ca0474a2a8051010e06243c88e0b1f220a0c17f948504861c2c1f284c483fb040c028808703fa01943c882431c16080421b8497290a0ee41f2902b0086048c2a983e30f7507f609981fc88870c1421b8f230886203473f444385fe0c14103910128aa05bc2218449205e0ddc815480d848603cc778818f1f6514b607e852c90132d841c38b668fff) (ReplayFast.packedGroup 6 0x206c3f88837002e26e40e394e10046259c937812f25760dc47e141c78562025447981f720aa28e416889bc8047025401b893b0e8e18ac00394590eca232c41b88c31036032405c869529c2259c937812f0ff5005e03580670412195c39a9275025e40043fd4007812a00dc0e2893b002e0254479862b12361d1c06480230eca232c41b937506da0dbc4b380071041005e04a803711e6071449d87470c561d8c05c80170d9a071c3b288c31196221c40d883709920a34a70896724de04bc04e84971f85132604a81f7041226e43508a3905a31b5c4df41c7812a24ec3a3806900ca35440fb820913721d94461888714721b644df41c5806e02544e1893b0e8e18ac2a688f2813f1dc445d403786561a4401b81c70ada07143a382fb0412027c16883f70df21eea168c9f909aa4b0204fc0b901920b44035806900ca005c7ea869700de272c04f88f7123e11d60498e28838b15b401b81c510121a5c23a89fc838b00dc19584c90ada1a4423a868d0d32296478981c48adb071c0fb803706560bec1a3856d13fa29343dd92790df228bc1ea8771217d15b600b8023038e083c13281f7006e1a443a3856d0f4a27b43b288c3110e28e44fa86d710311e9636680c701721eec94c81d88adb1a440e3832b05f607dc2b687bb24f21be41ea87472592286c3cec7711d991be615690a88adb1a443a3862b006e23dc4fc854d85764b0223ac06b00ca234a0e3c1c7006e1a44195862b0a9a27e447b84c9057611d20e2c32b068e07142b644c9868e27f20e3c62b006e1534348880913fa1d1c034806511ee132402d90a90392086c15881c68a9b031c05c806700ca04bc0b081d900bb017471f44d5a096247a0e2c32b0c560d1c3d98a62806f1a4401b854d0f3a1ea40e243718bde1e920e2c62b0e8e07140e3d039074907163a3832b00ce01940e1816105f61d9406480b905ae18ac0e281c7012a01a446188c911961e5441b839f06e213547038ed489ab01ac0338065061638e47a48f3b0f5a08cc26a86f912151ea62c7854c8f3b153401b859900b6163c03580670f3a1ea447d479d80d6019c3d48e428a9b00dc348832b0a9a0d1c06380b90f7220340ec879d0adb285406480b900d601a4033890f05ae085c79f856d1fc120363dc862b0656025406480b900d601a40338065121e0b5c10b8fa51e7e3f8473181c9038e058417d8fbf0ada4af4a5f47b994c61ecc315454d806e18ac4048a630a9a1ece15d890e8a9b00dc4048a6314b20cac06480b900d2019448782d70a9a0bec6a8868d149a39f403480651daa256c70382331bc5153606480b905ae2024315873f018e019c0328161038607641d288310f3a28542a68df51105153631581c3074a20c406480b905ae01ac2b68e13110500de40480370a9a1ee2264c1ed099100de01b854d8a9a14743d2454d8a9a1ecc24bc59903da016a01bc809092e1a4404a862b017201ac034806513ba3f5428986cb149a243c10b8463101a07b402d81c90b42392c01b8779052a3b2a406c0c7017207b40ec47b98db62962264c51d0f65125e1958347092e1534035806700ca1ecc28e805b2152058417d87b9283a132480085990b1628523dcc51d2152016c03480650e1a1ee410d8599121d1ee62cc8ffc8f6701ac03284690d2e5082348c7b90f66251440489610d2225743a2862b0e7602e400b90e50eca230c4648795101a13cc2889063013a244ca80832512b2069449a480d8e8a163c41489408d23258403580650a3a11a423186970d220f544a8833312a920261a3832a8f671ee42b287b28f770194033812f02c11ee602d87b9128a3c4c4a08ee10b3225823dcc32b00b6164c1a389608f6720944a2476d80d6019ca38432b90560d2409787b310120cac4f087b90ed91ece032806702ce0d24404812f065618ac06480b90f66250441f87bb101a0dbc41c882712d920fe0e1862b06da228a41cc06b00ce3d3c2b48f5290531cec31c85ed12ca2522404c32b2146203c4fe432b9012428c315806b00ce0194414832b10560d240b3811d038620e429a8533145e28542f48580907320e41d0483d8c4a23fa41cc06b00ca20c441a88610f2a15541ea846309e614742888a6313ba418c1ef89311a762932415c06700ca3ae2195c0c700d2019c1b6832b12c20dbc4bf94552186397c410826905722854415858b00b520ae06480c7004207bc13e86b524c520a62cc805b0f66163c3b6c8090692019403381670c56031c03580210eda0db44148581129a0dbc4b887830636397c410927d0e5e45fc13495490b7d20a61b6862b019202e4472894506de25c4413cf411cbd1db631581c3074220cc462876511461db4412c5ef129920660fb89f1123e4c6410489ec901f04bc1a4480980ce01940b3806700ca059409790a323ba2024854480d80d601a42b68fe68f77019c3dd856d1e9920263ce87fb8ff6166c2ca89e08ff726b42c789a88f7701ac03480671fce3d5a3dcc06700d2198403585ef24c91ece3ad8c448f634f1c41047a58b32016a3cdc4f30de518ae770899f0f4a26343a287651186221c4c1879b0b1e26243d88e3f0e6e18aa3d8cee1133e1e944c6858f025e2622315c2ad2a220f5431589948f373b843d2805b0f36267a3d2cee1133e1d6495d85ef00b6367c2cc89888f3b17bc95d479b8b2626323c8c12f24f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x347c23b93550db634743a186292386423219dc06b186e30bc61986d9030e30ea19bc6db187101ae03583370676338c66f8557190e17949d9455789a6050c36b8ce4867701ac2698557067633ac9fa846fa7aa343219dc06b08de134c19d8143117a234444d90ed02e64e5a19dc55700d60cdc23784d3028633cc695932d0676325485f85e583ee127a19dc14321462b2c15d908706760dbc5e2455780d611bc269869919dd11be61d8c3708de30ba227c4770aad0cde003806b09a6050c2f28cdb19ce269c6168ce519c6335c66f85351176234446291530e4a321c97e8ce1089e0d443a38337176d113e0a1800f0bae25ac18d844f176d1c960a186d7917a1e5437a82bb15790d46313814320fe0d447d646b5800e0cda2f2c06b0bca33ac6798cef0d3f11dc73245e589a601ac2f28699028622f445d888b118a0f7c4bb86f71a5a1c6c3b246999a3e342429a863d82e64d522f2cc3b186e11be619818788ee0f7c2ab406b8d6a1b94035816b0286061c66d8ce719ae003c2eb858f19b21d643ee41878d3e01ac34d818702d610140a186d707be3d6c2f28d0b1a5211bc37b871b1d9917961ef816b1f62222c464846f25fa3442237c88d10ce2214876853524c216ac2aa846f0ad606ac51f87c5105a17947ac86050a4a4112035c6e500d5031e1b78bc280d7031c37281430d321a7c035869b080a1b5c31e87078dce511a035c6e500d51be60a1890880d7031c37281430d3201ac34fccf119ee1d0c34ac1431d9901ae34d840502861be4236858700d60f7c7ca869502e61a7a035c4d31a12348c29a858f00d633f42eb89e88df31a6c20286d70c7b0f7c0a1863d0d2b1e1c685463d87be3e5431e81730d291b5e0a18d230d22347235ac6e5018d1a7e61f86950b1e27a4618469999ce1a446704695987e16642c78c350bde30c2348c7431d9919862cc8d128c7b411c82185a51f2918ae67e858f1a4515ce1ef890887d7028c02980510829048e17981410245050e7708142836717342438035296e170a0a1c3eb03661dbc0a18d2d290250542b7c5c90adb1d640bd44e783ee047493744d58d46195a264c6a3127d0cae67b93f91a45050e0a183eb03660cac1e6c5f71ab50cae264877702860fac0d9832b0dca356c2a087591c8e1e0c94489d9079a3c6a264c14307d606cc6ad85410bee391c2df83c909ce1b9421744c3800e0c1c94e8032895317242f687330d6e16fa0a1c1b30b920cac945877902861ad441043eb8f2206ca1a3c0070c7908de2e5853b0bda28a42f59297094618642b784a90db214a20bdc0070bda3cbc1dc414382f608dc0a18c99068e08dc0bd8143214632620a1c17b046e0cac1c78ba302860db43928719154e1d944608811061e085c1b8c6e5192508de0a186e5000e1df41f5876302860cac8e382e507220e3c1b681b3045a1a8c11b862f1cde0814106841a846f1d8c351832b05ca1c6426487651c3a07dc4658303106e056c1cf82b1046e130c1b88acc89931d8c3518719035238245638bc1042e347224bc1d310a90fae0a1832b071e0db439287191dc22f246978acf05760e7c4198815061e085c1dac6e51a510dc615b8a6c82871dbc695817b192a0db43b78acb0576050a1a2c1c914210ae60e482b9142106ce3b883451a1e06cc68887710ede34343728d0b20d21dc40bd8c8d177a2b0c1a4c72105761d7c9e443458ee21dbc36c8d0c83671dc43b78d0d03661b6468741b38e321dc40bd8c8d25820aec561417b800e0cac3b787190ee20e149b7817b036617b42fa85f31a1a0d1468886d90dd2343c06992c103ae3a520d9c0070ee20d241a28d110ede34340bd832b070a4dbc38c86d909e21ba468792c105620ed485681b303a2034a1a4c17b065617ec1a48343000e0e149b7847d29b24d8c39892d104ae50121a4c17b0bee1dbc68b8349068b001c383832a83df001c383417b86560e147cc93890ede05ec0f783450db2345c1a4d3431a590d161c28f9927123e9c2518d5a83df3e643b88d0719f2164c688417b86560e147cc93890ee20d240bd8d591a2105ee9ab872f070a0c6c75d90d102fa05ec2e485bf068a07ba1a4c32b070a0c6c75d90d10ede1dc42e787790d6a343425183459f4e1b2caa440678b92019a19ec6c521e50cae3b98ee1187e1dc4619832b186a17242f6861b0c321e644ab8c310b1e30ba195c7730c0a3b8461f877118661e44a1d42b9906a047e3ca939281bb17dc2c140c78d3e1d9a035c771210101a61f58816804315cc06e4007800e00841a290a30041019e2f6861a80cb0824368892480b70d0c08f4021800e0d0c407832b00d6019c03281670692070c08e80c70b02175c02d89fd05720084517897f02e6441c436938680b70cac0038343101e031c03480670692047403281670386016c2cc8941057200844f2896d220e1f547b34037806e0c0a06cc5d9293d031e95f80d880d3001c0348067067a19843b64021818e008415c818106e2001a195c00706860caa1b8c3851cbd0cae003806700ca07540b342d185ca50120e3c5d50ef1071639b8e3e8193172c93b40b9906e4dd204ac97d031e38a201bc7370ac1008e1b7946120c1005e34e8d50800f0cac19c832b012a00dc0038347138d001e0e280070e0600dc0039459019202e434a8095038a24ec3a3862b0eca230c46488cb110e) (ReplayFast.packedGroup 6 0x1b94696417b993205ec1e6856d083d1e6e2e68541085a16fc696846d04823dda2b6c14311a2454c2e682dd0f4641840b5823d1c8a17041d38d050a624eec696417b8b9a15b43a0817a8adb001c2f68c991392050c44188bb11a220c48a9856d17921d6c3c1836d055e0e5c28c91bf10a915b60a182dd0f4641840b5823d29360e9c2988d2d0c4e2282283c50719ea003c3b391ad0b9a15b2283c767001e141c2e687991ab51db635c8b4e8a0f001c06a800f0ece17342f68f2f0eda05b43d285070f363c34455872f0eb2227449685bf08da501ca0a47a58bda18623b6c00f0bda1d9c2e680e30eda32240bd861b0eb6070c3da8bb88edb003c07187670bda17342c7817b0c361d6c3ac81c328261ed45dd4767801e1db467a8cd719ee1d9c676841f03f64f6c456476d880a1d9c292876d19ce34bc1958d1b09f6535a3b6c76701aa134c0a1859923024f543c391af0dca34523b3c00f0bd717b42e4817b09ea1cbc2f5475f8b92050c77787518bca2ee236bceef083f356c20f8f8a8adb163c2b68d028d8b25dc6964699800e1d5c3758f0c8bcb1d6c0bd40d599de198426985e5192233bc691800f0b92001c4dd858f01a917960a188bd0f2a1794690468f8e9e05ea071cee101c5155e3a7833a866f1b2c87940e3801e30dc19b80e286e31d6c19d4337987e50ec61f8337185a17b4982433b8b9205ea19bcc2f07be0ccc19b40e3987e30dc00780e306760dc45c8896b0bda50ea1b8c6b9067a2cbc1b88c3a81c7307c61e8c3f001e0cec2ab8b912876001c3ad89690bda1e0c35c82af06da0e5c59780e30a32070c42a4557985e0f5e3a387651186050c76a433b986e30bc2028c2d07be0cec352833920590cee61b83df187e2e443a3833320ee30e43728c3a801f3b840074015842e0efa007c00f0286155c00a8c2f19de2d2436c8cf304823eb200ac0070676005400786cb0d1e356c37086990b3227241eb4699800e1a3c6ad86e10d9626dc1ebc37f0a360b3c1eb870e8d1f145c2e891608aaf0cec0078015000e3dcc0f68d5b0dc20dfc28d81db07af1b6c350433b801e134c34c800f09a60cec1eb90490cc21a3c36c85568d1f4c9468845579ab61b8429a81430aae05cc9cc88d10bae454c36d87a328562f222abcd5b0dc214d40a191af0c4e22eca4f85570bae3e2c36d942a8cc3198469143f186720eea1ebc00f03da005219dcc3f2876005400785170ba2163c9168c3081ab53ac67e400f9dc2003a026c04d147102061b792da801f02040078cf713561ad45dc80458e8e1a52007c081002a01141eb80d51a2214d44e484d302861ad45e4800f1a36235c3ba8875104605cca4f89292956175c19d8d04801f134c4e486b51792003c5ab85d10ef21b14696862704820fc41b6805a87e30b7415f400f82861b4c8378d1b02e6003c3ba85d70bb2208c3e48d0486771d643d540d589a60054040804507ae0fc44d886b5177a0cec5a680d50d8a34349f28ac287e31a3c1f881398eb604e21f8c0070d1e050c45d853500fa1b5c2ab85990c4e0fc43bb86c51a2e53aca0a43f1a0de0fc236bc68f16321b5c3628bc5276607e453f468f8da641bc1f88ed30dad0fc60a188bb0a6a0b743a385570f1616643138d150dca345a1ebcc3f000e25a42cc8c350b1e1744a758c3086e34f9454b4045802a134c69180451a41020600a808119ea322467784d307ae33cc9d9837107e22d221b8c6d306e10f5e26983d687e307e455f43d78d8a0dc60a1906f157e33b4047c2bb07e1020600a84d306e20f5c0408d091a1e34446468d0d028622f49ea88050f2a0f5419d8b4d056e090483182711eee13cc047846d098d0cee36980d5a0de4c92040c4d3067600541eb84d306e21a3c29a81430102325431388831176230c97e8c930aae03545d147258f2a537c37a40d5800e2614a0990490ba203542f78a288103050c0408ecd024246b2040c4d3002a0dc434787250da6050c26988bd0f2a4e6c37a8b55057602049ea4725828622f43ca939b0dea0aec0a188bd0f2a1bd41588acb27663eb40fb823d22ce41bc02046f98bae527a36bd06f1f151a3e6908c91028622f43ca85e58dea0aec56343d786e200542698143186e30f460f8c3b07ae1b4c9cd8b2e87af307c0a188bd0f2a4ecc0fb8fad27361bd411e92d7165d0dc626983d706e2134c0a188bd0f2a1b9469386f505762b221ebc5e5067734bc64c8143117a1e5437a806b85762b3a022c1430b3237e4689858f09e617449168cfc802b005403584d3008a336c66b8cdf0a6a1b6467183d706761a3c67046659cf607e4159804d809a223a1ebcc2d176e0d443a88ce086a30b74471433b828622ec444929f03ee12e2022c06b008a33ac67782df8db21a7c6794045802a01ac26980450db20b7c68682e187be4f5216fc3df030e1be43a88d24808b1b6c6848d1d0db2347c31484770286287200ac06b09a60cec66b8cdb185a1b6c673853519be26944d1814319c218943a186d919c64ecc9ea88d711a21e2c1a8804507ae21d443e82e105be163c00a85af0cca211c4e8455785ba1d1c450446f83ae187a19dc06b09a60cec6848ceb27ea1b64237433b80d6134c19d85570d321b6c26983df089e050c4848d248d3333dc2f286db19e117960a193411175155e36c806a86770cec03584d3028633bc69185350db2)) (q (ReplayFast.packedGroup 6 0x1a9a20dc00708350c1e003830688fb001c23e43b9800e0ee21e7c007079d0f8600383e0851f001c1474127800e049a105c00704150de600383788ce3001c3384061800e018226dc00709b514be003852e88f7001c23d419b800e066a135c00704d508be003822e8427001c10941bf800e06fa113c007044d0a660038298822b001c08a410f800e043a3d6c00714b91eae00393ec8107001c041429f800e0a7a053c007014d0dfe003837e8f53001c8fa430d800e0c323d0c0072215002600380088f37001ca7f46af800e1aba3b6c007207d1d9e0038f0c8ebf001c9bb42c3800e0b0a3a7c00717a51bfe00394928daf001ca4245b1800e16c2362c00728a11a1e00386868703001c1c0468f800e50d228cc0070a31198600394088c57001ca174505800e141230ec00727dd179600393708b87001c4524551800e2f1a2a4c007122d13d600392c4858b001c16242c7800e0b1a269c00720b112e60039084889f001c84440d3800e034a1ebc00720d500ce0038032833f001c83240ab800e3642020c44f01aa00f40cf800f01563e2c1eb8d1b039219842698143097201049a282b3159d12e626981430eea1b2c00782e50db24a0c7e3823d1f59067e22780d5007a003c26981430cc212e402087750fb6201c27a8d1b19ce067c0e480930aa2065a27ac0410b3233740498905158912e600391c705ca1d6437186e10d9a23b42ea85f70a821b6c3c1920707264b1452582c50b8e0d7c14486a12915113e06a8d5a8747224c9e440d59dc2035219ac89d1125035601e800f01aa32644c287a90223001c08840d581aa00f400784d301c607b420283350656341429983a30aaa0474a2a926f06721b6c5678bc91a521a8473a82171fe10e8e432888b0db21b120cfc32b001e050c1d1819e866b07b4071814311761dd4431858f100e33641ef83350b9233e429a85550747047493781f7217d0cd60f68cd911da1e6c04989051581067e2698143065643ea06ac0d5007904462f79213072616c4291811081ab348c00780d501c7001c17286e10bde484c371839328120444962403d801e00f40718ee102f7050c67b8eef17720e3c0a18cf71dde2ee40cf8d5a81c700f40078ee119ee050c3af8eef17720ce4175403d9dc200f2047c63b274500f601e9049007a134c0718d1b0286023c69740e98b9a3912071c03d01c6003c0a18eef1f1602ae1c7819e807b001c07187590bde00f42e880ab130a0ee2055c007007a174400780e324260e4c1c8836d0bde1d6426981430156272428c87c10c3902ae00385d1001e496426980ab138a0ee2055c5d102864e6c77790a5163100f600380e3001e484c1c983910bde17ac01e8c91192e26146438c8d07be113c64a86e50dce324c06980ab03a603a201ec0e3028600f4691832b066a1eaa01ec17b0eee17ac00785ef24b2134c250803d19ca0e8c68783331a4e1b9434f8d2a807b001c2f792592426050c45d88bd1dde37e49cd8889176e24f458c84f30dee1c9430f86230c26074c01e80088943050c170ceef1781023e0478ace82f717bc91684e509e9038e6ad80e309a6050c2e8862b02f6336417083df0dca242467f417b81c6174431581430b1e05ec19583358f0e0ed2071cd5b001e134c0a1862b01c6462c19a8d051a023bbc9d98bbb03ee0b9419c82fc883f284483181c309410cd6003814305ca471c85288831062163c6978c9916ae28440e193f10c3618842fa8518852f17b449640e38c56134c07182e102f7163c3d540e38bd618ac372817b0b1e33e466c83df01c505ee2698d1106560a5c69440e389a61b9414b8cfe81ab163c67e400f801e024419a400f801e322467780e3066a035426981430db633c455f88bb1112205494f94c503ee12e45dc400f81aa003c19a874f0b8617340bd85410bee1b647cc86db0a921b5a0bdc00f0b86173420f80d509a61b6417084d3001e038c06a841f0b86172436c858b02f5170e0078799083e038c06a800f066a134c3b3868f02f6170c36d858b191634045608cff0cca1ae45a545c389a6003c07180d5066a107c3b3868f02f6162c170ccd905c234020bdcc8f1a2e05ec36d8d15158a19943b64549837205fc2a487a08aaf17b4a4d941f0b85107e19a800f09a6050c64885571a26107c67e85f71f320db496d441f801e0cd42ab858b1a250cd600780d5066e001c06a80e3001e134c0a185e5135633bc20f86ff117a1b6467987ad0eb217dc3708f0d059e1e647d6877704820cd23d6ccf719da164c674441f99ee050c644875119da020420f47518286172436d8cf122b21d422f2c0d5001e17943b387ad0a821d642fb87830db60e343d086d78dae171a3d6cd5b01aa003c37fc5c90dfe1e9236bd2531c8d179600785e50cc21d9c36b87ab89a60cac9ea8d2c8daf050c36b47678db203522f2c0d501c6003c26985c90db21b6c3cc88ed0f561b6c36c85c90bca1d9a3d5c1431a3e34744c98b508f3750645ab47678ece050c46891530f3632643d4c58f19151e6e3cd824120c22f242c78bba8f37505c696476782862d5c5a991591631162633d85888adb05ac72240d59dc20352283c6250e924fea1e6d1b70b8505ee8c093d51a2d0356071800f09a603543b3850702f615b42f683cc8adb34bc4b58bc905ba33dc2e68143214a2d5c3cd8d050a661d343c58d290cf2) (q (ReplayFast.packedGroup 6 0x16645724879980616645ef466b8a6a19aa43bc541252a16fc92292530b0121ce07081b925260bfa436cb990b262e52435c3f907ce1a3a0e0c1c1037a16020bcc22702f250fc2e348698392182a0e6c1cd02cd036e3ae80da808f395402340b585ba02d2433c1c92281217e3a2874717d91ca62e4872883b7076c143485d8bda03843c1485b825e49ba42cc0f125bd04f60bb813c90af073c0b0484d8d9e43ca425c5450971212616e803c870717241a9438186860e0c1c0884783a21872422c7730ede2cd2394c7330bda1ca2421c5f301a50e5e1f69502865f0e5c197483fa3d220e6373848c901b20345cf482d833617cc1dc482b952a05cc55748298ee61dbc613482795ce163c578410b821643523e0c6d12851040608087c0904b4bac878852a84d7049c135481988d63ca40b048179892164c62641a3834632b42c78ca2901f4eb488141dba5be0a22057c1db0a5e02ba284c63100e50dfe28d850901a5076605f80cf03b1014e3ad839706fd011e029804708d517f62fe8782901b0034233480988ee05cc9e247fb8062007c10747dd83aa291a3edc53b0b9617161a9810b0b891f560cf8738807f150c01f47cb872e0e5428647c98a761ce2286c50d0a42034a3e3c4210a96177a3e2cd5d1ad91f0656f859315c11ee6458800e87ff174c29e819f024e0ffc2b146858d0a16023d3c10b030900260e980088f1b17bc1dc419b818e0f5c0cd42ef85de51e214fc307053d1be691594268d3f1dbc96d469585c625bc19c864589a60bf229fc5430f5501a60cf80688943145c331403d848200f21dac5d913dd02b604980ac801f3b8400742e18c060c6211bc5d90a6e27ba05ac241202901160b985370c89003e1da800e807b11dc29b817323b616ba007c0b5008a348c39e803d001e050c172812f060607dc45e888b0db64a7c69440a78b9e029a05ac0b5008a348c01e800f19321cf461f814311a2454c11b8b570e7a30fc68d8325106232640e49400846f04bc366896f1e122f243f38d10816b011400789471a0a1ee46888537187e00f40b985cf1a4604bc4768563159e2d5c3c683d503f234b40f693b719cd011602280b505c23242053c0c7014d011605a84a1046e1cec01e800f028614fc09790f724de0ce40fb93190d2a174c3ba80450fb64b6c1b686db1cbe2d4c670816b26751a5693791c7007a003c3bc86cb0ac615748e98059033d14fe8e382e50e7600f400781430d9a0074097926f12de07dc1009319033e1dd445e80452506222c129855f07aa1b6c9638d24894302d400790f706721282291c1c911064e9211bc0b5007a003c2e788ed046e031c2e782e5025e4a2c93782df21a9029e37180a6818f17d4a6140b5818e003c05a85cb0ba6321c6468c91007a1b6434f8c94816b003c05a80c7191e17e42c98c8a818f02d4007812f12de00f439d81431106230c97e804525b61b6c0638c38808b01145df4333867214fa05ac03d001e173c47680b51922307c59d812f24f238fc2b18c8d0a620f5455381730db207e464a81ed276e321a05ac03d001e173c39d812f24f238fc2b185310e5e0f5434a83330df20db401e800f025e1b842e78563128e1cec0a191710386186c31085f50a2e148c3e380d3072a02d237cc1430db61e0c61c86f91a151a5600789470d291e3636c803c8c8b21cc3c643b5804a003a01ec00f004a00f21aac88511220dd2170c00f025e43dc937833903ee2e8c98c8747192641e43728627192900f6770803c83373c6406940b5828652c4766403d801e00f4097926f016a1cf40fb81432766256c45d88c311124a7c322871b0eca0ed469640b5801e00f487b833902860b84691403d9dc200f464b8c91183e003c05a8c8f0e7a050c46b88750fca22ac0979279191a24a46458f8f03f6321a05ac03d1932003c0a18947026a322a01ecee1007901ae2eb87a6807b00f405a873d033630fc697806b1a35066e05a803d001e0d540cd47bb8b961e621aac73d028622ec76688890e36190c0f7c3d52785066e0f7873d02863b3445d871b0e3a1d144448643186233ec1ea91c519f2527c3038df8816b00f40078c371a46344c39d81c90b2633f405a8bc10f9e05ac0b994951a1102d669089bb001e050c47585d7016a174c4d98cde816b066c3e5403d801e1ee44a385cf0f761cf43028143117623444629153016a30fc4e48d051a2205cc29b949f0f46175c01e8bc8816b1cf40a188d122a64bf4766871d0e3e1d1405a8c3119fe05cca4f83550bae0db418d47bb801e251c691869599fa1d1434a47b98b9e14ec93c949b0bda480a3a8c1730a6e4d52335c17320d915863ab87ad0e7114fe097910080d701aca8740378ac200dc29f853d040e0804019447d817a4272010d0311de640dc81a8f55004240b21c2c5ff01a50dfe2fa878283df340c2c98d1880830bd4335403d8eb60ee2007c00f007a07bc02042df830209a410c926e853b1b841bf4041801e00f40208d5b0eb20d0c23e417b870a4dbc17282d106860c7ca6c936304ee079414e81cd03a2136c12e4041801e00f41c2805a807b3b840208cef007a003c0bd8cf703da335c3a882df19d5028607780a0842b189406ac09304290106770804101aa4122020cee100811ece9158e46800f001c85a4291800e0a42082c007020902ce00380b28cbf001c32f46a7800e) (ReplayFast.packedGroup 6 0x1d9446288c30c7e37046b7873b1176256c9c081f724de430c39392488c7f1d1c3b288cb106e07241d2863f057621ea31fc5991afa18fc4bc45e9918e471c02e85d3025e216c100895c8813253402e8cc5055a04bc90f807520b901764a6805d081219242f447238b3630ea324c7470eca230c40d86d1119620dc10494e110c2231439d8eef013e192439187d718d11c8e3918209118e49bc861811d024a056414c83d50aaa019c6b346498e8e1d94461881b0da2232c41b820929c219244c18c508c93082448186d10eca232c41b88c724de4c5c092824f05321524a4045e9929a1d1c3b288c308121cec1928eef0ee217a46a58d33188635044ad81f724de430c393858f1a7117a602e894d0e8e1d9446184091dde1c8439d8325119620dc44386490bd2241c2e4894511fe1de493781f704fa06a44108b0b105e3752483c7210ee2359c37b8dae91ff471c2e488ff1aea163c33e8d9691ff256c0fb90c302b2019a324cc510dee31e22f4c94d08121d1c3b288c31dde192444385e924de07dc0d48dc10b3235d22f4c2e5238e17a43ac87270f661912393c14f01b919263b889071acd190e0d487c481bb15043ac80dc8bd31c844bf86f70f891026117812f0e8e1d9446188c50e76027c7779279093a36bc93781f712b501764a6874700ba1024104822f194a163c65885e9130d139e2cd8c94881301744a68cc5045e0ab62cc8ca480bb253464d8cc911b601744a38ca507be1d1c39d87651186221c19282ad0c92139c61342ad910e218432187270aa9017646d894d133632c447f85cf025e00dc71f82ad00ba14f4103840891b725343a38cc50b32329446d8cb10bf2172c4c3ccbd1d9926161ea946293071664639497f9ade25e62c98d5e91b725342c98cc48c7f0b948e386cb0eb21b84476874f11b647b416283e509821b6c31f8288923f08243698303123e1cd48bc491f8412240c18181bf0e6a3f5a46dc6b90dc21d64172874f0dc645ac069837f0132131a0e0c68d11b5038e2f780e30182546c28e81c081c71d642f780e3063107063ac86e10db6484c088911d123e558c0e0487784121b442f792130dea1bcc15884f30f820a1c30f81f1048e49d22f4c5c90bd225e4861887692f3172491d85e924a621dc2c0814f24dd25c67e0858092db085c76f463f849e18fc3b6496b86de4a6c34946018c020b124b3c4b90d5e4e8a3fbc12f0fed08be097822e92cb09d4138823d10420db41cf8267299525861048903118e49bc092829907da00cc35c82f0879718b41e547f78fee13342e983fd040a0834148495d833e15724accd610b2a33d24abc209120634ec17e83e907f61a3a4aac75709061ce24a9c6c90a3a1a5c10591b3262a44a4a2d9457231e1b6c2d444b3a7fe12ca32ec76f0c4e190c9a6878e845f08bc48182090cba49d4a2f84030d1d082e481820a85e30bc412784d986d2547413443f987da1a3a1adc35b09721362156c2ad07f2080402e49518d9e3f44a67494d8e8e1dbc766437b8d2e0dea4a5c20907ee19724a4c67d238e1efa4a2c5c911d9250602a8d68804729e40118aa0927f2ac42cc8aaa91bb1a3446e493d87de1a3a49dd115054a208249bcbad0b322e9a49ad0df240d241e2cc8da68adb17342b6485d8da61c921c2c60107091e365dc859517b11c6660589771825197649b829900be1cd400e426b92061b44a3991fb0cba100c13546398e6e241a179c51d0c7105de0138176827b0bcc09e45098c5a142233ec7590f19170e3a1867c83531c640d444d986b6170a241c73110b9036e34680da88870f1422143978b9a120a1adc631072d0c8e39d84d883e30d6c0f841138646044a498c773293d16ce3b785b285db1cf417642c18e960b02496c68b1e590d9e06683668d0f1ccc343492b8ede3eb21cec73d0739249636394fa92474dbc72c4061a9fa0182117c903045d0a6648182988f374dbc3cd4921963e2fc427c9062923f484c2f7911d037a4c9a48dc3d30e5e1a2242ec73710ba526a48bc3c7122b015c20647d58eae1f52489c01d2779243e37586a692170fe494b47d58f5a1f523c4c53b0bda1e24a4d411f823e2322483c2e7024e06b434744f587260e4427a49058726398418d48ff8b1e3292259c4b3193d1ef63de878287f30fe41f3812711f7067c71f48f78e7622ec76688890e361d143a3864317d523d69ce846087971d5c20d40ab80620f2c05548f3805e123a478c36d274e09c2469c16711a655aa472c8e526e9069e10681a6875317bc90983a90c3d23be0eb86ed01a523ae0ea8926914f11dc453475f91d61d7c5ed48eb8b32164c5ec48e9980e16645f148e786da24aa2fac51f0d3217d437683d6909f213c90948e197ba163c5f548df8e8a1d1c5f848dda3f6236e9c580da91a705a408481668c7317d431c45e585ca17922bdc55d0af6049a467c1bd0f0523363a3874318151d7e2c78be8884311a423584210819179616282772a3905de017801b0ebe1794126817701a5082e10582091132049418148c7840e04ac937464585ca1914a2a47678e5e1d9a45fc09315b122a67688ebf2a163d92452c62908ee02d244fc7730ede2a82268c6c90a260dec1f984d11e6609fc31883208f8b36343e2474f87263f1230ec47b0dc20e343a7861c90bf1d0c42f48998e6a0b9c17488978a9249c2446cb0310f7)))) (q (q (ReplayFast.packedGroup 6 0xc14439827f0ae907ee0ab930e832f1fbc11d41719dc2334a09ac41903f503c693c8e73099a0ff42e986cf28be481402882910406026c05f80f1092a4362029c0530b9204d42f683cd09d6123c2ab802f02fd04d61c787fc80bb014c37586ed0a32125c069402380460174309802300ba30140b88197025e04d452d859d178905c602e8023181a30142cc8be1025e1cec0b8853924f2157c9af83d511763b344448716832f16645f04171980a04d62c98bee80bb017409a826500460bb402e876f0e76065c176805d026a05c43b7873b1d9a048444188ab10ed065ea8088bd1d9a22ac44d81210e821c6c19d86bb0d5611dc0cb82ac85db01740718134855b2e9423b8baa826b0ab40b8805d0ede008c39d813505da3b343a2936702424e6c58f42ed804601740b882ad12a61e342c7859b177504d610486d10ede04d4766859b10be1f0ca584135826a2f62156c17100ba1dbc011873b0fee08bc4a3812f2a220ab444188ab1d9a1d1442f94b1179a1b6c49042ad975216545d14197a7262c6a0b8c17100ba008c156819704cb17444a441978ede1cec44188bd1d9a20c444d871b0e82038c19d81210d76099444d8197280e19e423b8b1a855b05c401182ad11c201742e8876f00464ecc7668745214a2a140fc8b1e855b05c43b780231d9a23dc4708745179a0f7c5ec42658d5611dc5e84197a4260db444581970e4a0e843bb81c325fd065e5d294f1174d05c602e85cf025e158c1ea89470ede23da08fc91f1206082469d82fd02560fe202ec11f00461dbc3b1805d0fee3e2c8d2869110f10176011876302e20ab40b8811f00461dbc39d86d3032e22f402e872511d105c608f8023243e04bc03a905a823f1dbc011811f04ca008c39d88bd0f2a1d8c766874310f21b6c3ff88e90dea07ec15d8bac823f05c4011876f025e08bc766871d24f2047c52d8a5507aa0bb45db859d179d0bb63b7873b05da2c8c5fa847725cd047e82d806f023d0bb63b7873b11ae214c2ce87f5177909965e58599179d05c6011876304ca05c4156c19727661ffc0fc8579164509963b780231d9a1d0c38d873b110620c445e888b0ec605c449b81970ebe3e2c43c90290ffe175447688e905760e94942860d17b61bdc5e7417180461dbc76687430e7622f4445812f24f2099452a83d502e21b6c38c42659d9a217c36d811e83c32e4c2cc8b98832f4c845ee41718ede25dc6008bd1181e229c5fb411f8e7622ec46287650e8a22f43ca935b11be07ec5e6405d8e7622ec46287650e861b6c43c4023804605c44e9819702e2008c02e894d03c21d1c39d8765118a22ec1328773119620dc4648795023e320420f849c823f1d1c3b288cb106e1cec46288bb04ca1dc408f88c310020ab417688e50ee21d1c3b288cb106e0bb48a081c300ce163c6c342ed8e8e1d94465883715f62c4403381c314210ab66998ae51afa024c15a896484cb2e242a68a7883c3253402e802302e2065c08f80e312a6505208fc7470eca231439d87911dca22ec5bb811f1b71065e0cb817113a6008a0cbc94d00ba05c401187471d9a2d0c64d8093197a17241b98ab719a20b4c15a8def0652395442a417180ba2534011817111b6065c3a38765119620dc46487f1118620040f08b7d16064dd41b68821047a09940fb93ab20ae371436d8dca84cb471c3fb86cf24de049409594810d5e3fd20f0c7f70e8e1d9446588370b322d944338ae482e301744a681e102e2065e77787470eca232c41b8773108a31cc0e49141154105c63a3894d03c21d9446588371186200402e8eef02e20c440cb8b031a8e4dd4159809311e1065e17287470eca232c41b88c30fa6065c08e926f21aa05ac15641978392450445f819682e30b940118747129a1d94465883711861f4c02e885b21aa05ac13282ad2702351c0498170855b07249339141117d09963c88b7683c31d1c0f0894d00ba2d0c64d8093198a008c3a38ecd197a0ab40b8c12f10b600ec29d80c901460fbc7af8df0804701744a687470e7609943b288c3004605c4176832518f10bb65c087470eca232c41b88c90f2a3bbc9e682ed03da107c6ea42ed9dde4f342e487790f222e043a3876511921fc446186d511fe1b6c9378dd103ee4eac5854171929a017401182ed0e8e1d944618eef12b61dc40fb926f218605640b881f900ce2bea0b8c06716ed008e3a382650eca232c41b805d129a008c5c08dc103924504585402382e2008a204c1c90f69008e3a38765119620dc461881b12b63b3442281f9004505c63a387651186256c0b8831103f22232188cb7d0b322d92176c7470eca230c4ad8ecd0ee621140fc8aa084cb2534664826505da0c4465285d11336163c33e8cb0862304bc90f80751962165464a42ed929a3314156894d198a3324132812f243e01d49a14265929a326c3a38265194a0f7c3b288c3118a221c17642658e8e1e444c341e190523b320b8c12f24de07dc0d48ecc80bb25343a3805d0da605c4104822f123e2584092812b05320fcc0f087651186232c40d883729c21c8c62841e1845e139c652417180ba1b4c837805d04ca253420485e90c7e1d1c3b288c11022230c40d86491ade31cc16e836f0f4641843498311149205c40f087f90b1e1902324c1c911460dbc2cc8c508c7f04bc90f807523ce003a2f4c409129a01742f488c70e8e) (ReplayFast.packedGroup 6 0xd3c39140a5804a059406f86a300720d0c048830505fa1cdc39882e90cbe0d6c2bf83b7014a1a8c3dc4165803200ac05b80c5238e01f4a778903057a1a94205841e81bf02443ae834301be073417f82fd00aa0e6c0b281e90d121c0c36e83e0839b02440e681d1053907361538703076d037e048875d00720d0c0e6820305fe01540b2820503d2078c06f4203868600e40e680910e6a0ba417282a705f21a9408f820d0ca612e4141946908fe0f84153827f241607442ba41cd85fa0a9c20c86a482cb0be408781250f55057e8e3807d0da61f6201cced306860244875803907020d0c048802502ca057c182945505fe183c966873505d2073494482a3041247a49b2820285470d0ca2a860f05fe13c435185250e8907369668311041a082425c9365039a0fe48f48202839b4d9435181b728d2195424887770f31057e01c81650702009404882a300aa0be41a08125039a4c044b3815e839b0d0c048820113b600ac9158427058615f40e6434185f20154092831104124c044b34311880a112a151c6a30a4a0d0c86182fd050a183c39a83410cb20ebc02b83770621059601c8381068613dca2a82ff0bd20a9c15184ef02ca05a40b795668bd30d0c18286a50412482c0e8816889ef00e41c0809109ee18b42f4805505f20814104930109f117a6048834305fa430c27b8025025617a4214948f0d1e34ec03e45e981220d0c3ae82fd0e6e197c17e87370c420eca27bc02507021a940078405070214941a1833e850b0bf47e982e722b5057e9b287fb085d00e601283810a4a0d0c142830502be1a8c73a942d00720ebe55f8acf0b322b120afc09106860a1417f8735060a0e04012873109ee083410486490d1e10a430d83bd28d24bbc29284eb02be0744353415f875e03fc0af82af242d13de29286a5080a17a2142c02507020d0c14286a3025613dc73a942d068201943248381004a0a141a1812b09ee1a8c73a942d06820be40928967012113de35183430122430c17e860f0e6e1cc439a868f1b3650b41a0865907821a2a1a0c525080a003c1a084f720890a1601283810a4a0d0c048812502560a1417c878d238e01f410486b48f1b1eac22786b58d4a1ad400742858256430c17e82e70f1a1b5c0458087050a01f23c6c2fd0e6e02443ae84290d170edc32fc14b0b0918863ae87810afd00e627b80388c3710a41534417897251cc3bb945e87030e041658139082d177e2ef82ff0e6e1cc42bf45df82961602278c05706ed105e1c082cf859e0244165864905390e061a18091004a0e048be919d03420b8c07281470ec248942ef8999082e1a2ca51438186860edc0e88091070253bc14e4381876e0ec404891c7070251540a584ef09e216022efc7610662078c32f810f2456177c4ec4495892a102a271c6210c3603f490484e30a511d8e167829c8e8b1124007472387de003a38ecb53042e2c6238cc2ad16251c5e0f492068d77481c9d1884a8d6b22c48ea84488ce318bc36186708c6b18d427c4095812a38ca29fc2050c5a13e681d853f006512de4898a5488971a84292841e8893112c22484451d2d112e745844b2089072e3658779096e072c38744f789f213dc27e8ada89f32c1427c8ad48ab7156c3bb865a8d5734bc67384fb1a3502460128090836306c409882128d2708340cf855e8583015c04683c3058102be0578efe85ab0b541c583b28c93471c03e464184fe44ea0f8c3b1076e091c0f882848c7f0c4400742c18d1e0b022f4c33f001d08fe11f855e8b3b414c6c085971b9d165639f84d681f303e4a3f4579842e22a22a6d34b259e0f0434540f38912171a057cf73015d0126079804889cf015485d8739051e18c410744cd9382269c4b4891d12f626c21dec65307790c8604d8320893f520c0b2449791a60eca1ded3e708150e6e88983bc81b70e6c06d4495878222c220cc343060a04ac17e82e72186487420c4447a38e0b9420d441f887a003a03dc4e10a590126182804902ae01ec07a83b68833254408f83ed00fa1b5a1fed22b21820daa1fcc7a10786081420540f381e64c3a02bc05700b20c121f7ce671ca10e965798413161d0cfe81a8e81088e40b2194c7e51cf90c467409035088240c2176c73507a50b0609382fe855b2b7423b8afc812302441a189391da60a4484d80f5060a04ac03d42a184822da2132cc7b18221ebc6d840918122356a108c4e503f714b48b783b682e318a416040db82e2036c0fd41b58dd617d431081b511dd080e15186ee81b7024453082a11626377c1a1895717160ad4108844f0d6a1d6437f847b18363734a6d80db04ca3f7c08e83ab04050a86108809114c20d0c37f8dd7004a35fc39f8a6106860a84a2a82ff060a320c39b873103ee1dcc45d8889253e376c981878108f50a866e6811d04cb00946bf873f02f6320c1368dbb0a8217dc2ee4211804a02446bf8a61068636842c58dcd03aa23ac49c805b1aaa0a84101811d0422375c4ab82d500f21ad41484211804a35fc6d0853314c20f7c2aa886511163ec46ed805b068624e415086b50dd60e348c7829081b7084410b80db1bb507ee0b88343004a07ec5308d2d1afe3f1c2c68dcd0dfe36820fdc025068622e493d833f093e1cc417f81fb052209946808cf30b16345a148c34303aa234c02d426584ca3fb42c68d8e84cb3ef46b74203a8aa)) (q (ReplayFast.packedGroup 6 0x358c6bd8d7718aa1aac9f9839d85ba208c1ce46b582be2d1c5da8ccf193a32a461584b3197e334c3a5873f11491aae5f28d7f16d212fc62a468b8c8e4b1c3128dda8cf3455c1f7465f91e648da32ccb47176a327465a8c2b197e212466940ad8ed202b2320cddf1aae30746d18b8d1b7a2124642463f85ba41fa31bc9030d5d18d63b9876f190510be66a842f199518866d88c7b0fd2304230dc2410441185e4279213019e44722fdc26d198d13a663b836f181112366fc939b016110ae665842b195107fe3ba9171106e284459c836f165501ee114807a8377060c0dc81bb0f05013e492804f03fd0f0e36383110d7e007c41c42a988064db2098c3c70c2d049e39b873105520f0c241848d09d2033c18c4069826201a409345e988ce1c8a2efc753034349e40d08126815f42f4057459b92b2163c2cd8d028afb0d1c2ba8739006242ca2bbc87d11a115d61a3803307a21afc12dc6e904b515763b9844e8603120c033833b060214b63979239293514a629a878a852f008c14b842d09e213de2708ecc89e31dc43b9834529da319a14bc85f03461d7c6b88677052e0d621d3c7a3074e4182271c77306b3205c2c7859918b10d163b9877102122ccc611834518c5099e94f84fb06b2099c94244e18e861d1c43c44df8ee21dcc625859918c503762fb875901ba233c18c44c38ee21dcc62b859318c512a67668eef0e862e6a24ac2dd0c4a42c214bc36f0f2506ce2f684a9052e06cc98d444f98ea1664629444b8bda172410884c2874f08f40b583a68323334c0c88dcc888b4cfc134843f819a0974a8e443b98aa53845f2442f99a619e45a3442b999e15cc64e44299afe2da462a8be5097e32a2213c0931d19107e6ec92c31995106615b8f6e875722f441e83aa8807100c49e43f998f609045c143af875e311a1edd22b21824ed21d7cc9d17ae2d6c25f8d54875718246ed42a19afe0a8462a42ed8e5e1cb41e9421f8e6e0bb2028c63b043e01421cdc63712350e06a7294e31f9504163c0810506c50dde730951a869f0d3c822843f20810d3e222843b20990d066b98d8109f634da19fc1730fa10c46a7c8286854f0a8c1538d76859f1e8c160c1731ad5071609781c4850731ec6088dd705ba0a0a10ec21d24210af6777875e854f0f641ee8d4c85470f6c1ee8d36850b1b7c1a9428398f625d45c1427fa0a61aaa132c4150d861b14154423f85fe1cd439887370aba08fc3bb82c1055108462e49268838b071417f413985ca1a3c10f813884071cf491341fb94724a7c6ed41f18d4e139423f84c681e711ec353887301e5073636a81c681e717ec07941cb8dce1a9a0d0c48b0fb505d61328d7682cb17dc183950709161adc347920682bf1dc43b98c6c82731cd4028868e822b1dc43b98c6482131dc43b98c6a81bf377c9d98dd8815f4ecc85f8d4f253e0f7c6bc40a593c627fc522858b142d02466b58c551a6e126c6b1407b9b0230746de87af1909014624292108093529447a4007868601240034043a456161201cc4950891001e00381d500720d0ca4880908073001c1a180910072010c05283b703ae0a72021c2cf0073001c1a1809121d600e403d907104120e6c3528051285a251c202804280a30d0c048800721d600e403d82090d4a41c4164828125321014007833f09ca14a201cc00706860c1417e807b20e200e41db8247051a1b1c0f84039800e01ec8388343012243ac02883ab007202bc48186fe815f0d0c3528405050a010a03dc6490686001c37f809080a3001c90980908073173c27140078686024487583430122001c8be81a100a2080410480391ee602bc08486a08073001c8be80510412080401c86d301221d8417181a101be47b403d81091bfd01ee043807b0fb1042617193dd0229037e02885f1007101ee04680b7018a05d426340518272001e01c805100f60294048800703960d0c1db80df25120a7428d80ed098d037e36d8050814b471c4cc807c80f70b3c028c007004a00e41a1809100f60424052928902be037c18282ff0e621cd427884c700a21a3c21386a32a0648d404c86a682bf13840fd40df8d460d0c06f8055251204240af83c122ee081436b415f8686131c3a282090c81037e35181090686024417e873505ce13c4a81812b0dae003c21381fb0891029601c807b0212001c1a180910852029418282ff05d213c425c80de8213022c04391c700fa3dc40af40a58122001c01280390686029402a82f90a7e45dc06fc21101bd02961a18211021101ee003802500720d0c03d8203014a0c1417f827f05d213c426383c90972037a052c039004a001c03d8203014a4a240b2827f00aa073426342038032021c04691c700fa131c4819176839b0f048bb842f04124d920b2d2890686024417e873105ce13c409586d7084e14b426380ef0d4d0296003802500720d0c048875d085614b4084827f00aa0be40528201041218d48f68002814b0be402a875d014a08643d5857701f2059a084c34305fa13c44a880df8d4a1d12003c3430122001c1db83b10f02177a003c02502ca001c3b18090814b0be422784e70e7204242844007804a059406f86a30686029401c82ff05d20d6c0e680910e6211ec1db81d1000e177a0e6c6a309be0d0c31f40a5804a059406f86a300720294092835a814b02443ac8025014a0be40b280df0d46) (q (ReplayFast.packedGroup 6 0x7e426b82b519a91c860af833f0cc71cf40e486de8a0f07e4283453d868600a40c4869d06320c8c8ae882e863338fc2e7872f0a7a158c06383190b3e17cc90d84ed02ba3ca42d487b880530d0c42f802909e23b320e1c85f1d9900a642f83430052070c2dac1091d99070e39d87651186070c3d0888283871d94465883711921e540e18ecd0ee21dcc59941c39422418c0e184f30cc500a61a180230312132471f85cf0e5e158c063830327d2016418c820f0be600a43c944c990be04563b28ecd11861dc43908773022a221c62586f7188106261a1830303ee13240c487f703ff0d140ff807b9b7a01ec9b58dce83ff129441c82bb10a2057c477873f0bf622f40ff818f0b6921465958b87167223ac5bd4839960e2ba455280e70e7e543a236cbfd16f24eac6da4189868607dc169883902be11b43b186590c8221dc00587670832062439f87750dbe208c1c18477075d1d9e1068205033e1c1c3b383f728c51d9e292827f0965002e5898b0f14f62a94073800a89670aec80e446d90720d0c31786c30ece1e342368189094b057c65f8ca9196a30ac66384b30e7e03620c4c15f11de1cfc2fd88bd11a21b7c2a9818f0312214487681c9094a498469f483986860d1642f8765119620dc1a28ecc8ecf1b0c317878d00c21c1c0db947312be513441f47078ca6518a264c303041a08140fb834313a61324011849d0ec61964320887711f6106439f88bd0eea226c41183af0fb64e54379c8a31905132618189d3068618bc361878d2532529438387390e82132441c84810ece1bcc47acdbd19aa2c546ee8c8511d63072379c9d30d8618bc3c69299099220e49778e7505a61bcc55d8b47176a333c64e88f3856a23c610b80931db51bce4e981b70c5e1b0c3c692990992529437991490ef71dec30f48ef9ad62f946bd8ae918aa23ae0b987e08de7057c94c846309e637e4379873f1156206c425483987d220e23b3c34303ee1d9476688c90ee21dcc3d087f1153a319c5cb93ab16651ace653858f196512060ae909108c50e0e0e48dcc82db0ad496040cd8bda1f5c1c180cd0daa05fc240816d0ece526a1c1c6b30b9217b41c183cd0e5e0e343c148df91be2dfa474c629026911d65868b8308ea3532048c0911afd239657e8bff1b6e31b45bd8dbb042e09047ee48e19642085c5ba487b8126354a38fc71f007a1d243a58bf2819b033443d404596fe364c63b8dab1b9a01146a448df960e372463b88db856a002a469c15f1b2636ac29b8c091b9231dc6e1874b05ba1e2a2bccb07181215e46e448cf9ae60f7c6a448bf8726547a45cc92b19a522a691583d1073506e6909925103724472453cdd917060fe46e18ccb18f630440e482b704410176604916517e5014e797805d0dca014a452c635183a368c6ef8d8109320b74299874d0c4e472a451c6130fce36ea446c63518c22ce42c682b7001e22349a2476b8dd61d5c3b5441f970619e420f488d8a22070c331476b8bda17242ab876b063521f672f826910f7033c37748799af635fc31485b31afd21de6db8c6d16f636ec15b800a883331545f28ca916d236041508418903f32145c6822912ea377a3d5cccb0f56207c3ec432f8eb60cba439c3230c6a31545f28ca905421d82434c15f0646332c63d8dd31aee30443d58dd726621d2c16e901690c7057c39e88bd0eea222c4118fb10fb519e633c8cca8bf7057c3ba85fb11ad20f66d88d99107a17646e1455593fe2604518826d14890b3e45d877510c6208c2aa8be5059e32a2432cc5518ee21862cb8c3e905f057c45e87751116208c41748538262196a422cd9d1b6e24a46e443a7864622f44458845064622f444588530eea208c1d38861253e3772430d29f182e2e1c6e4836f056e21a21d3cc11074e1f42429cc7f253e31ea2fdc87510461fd442988650bf62182432c85310c209b40b987a3181121866c5858b1b55214e6b18d6b125235ca1cec15f1bba368c6428d811bb2307424c85330739212e62a82cf17c920be4178845a7ee332a24ccc850452307424c8dbc907b332c33c817480c7003c191815f117a1dd4445882300c620be3ed929f18f630443f38db090531b3c39a868f0802196a40bc8410c2d1efe36c825e8b8b17443df45c1a83616a2056cd57015a2e32247c5c5091e4e3c06792930b810eae1eb846286571cf41d542a7854e0caa3fecccf193a32fc6698cc708ee253a11fd233047d00f601e8c7e8ff331fc6ce8db7182e354c4248b868feb318463b858b18a91fa66cc8d770b16370a224c00f054e11223edcc7f1b6e1f9c60b450785ba141a34dc15f199631ec6088db1261219e663d836f1821112634d8ef91f2a062c7dd81570cf211223eccdd71ba60fe49b947d19996375c63d8c1113d62e0a1fcc3f91bad1aae355858d1b421f445f947ab8f5630423e8cb6f097e31823dacd4d1bae31ec6088db1170621246cc403d9b3a36dc6a9803d170d1eae6eb8c7b097e2e0a048cd7b0c5202420c6c405001e1a6c1538f251f2a063477c47a18ee21dcc61147999b3a35ec2c58dc88f271ba40cd433f9a9a31ec6088dc31b622e0c049833e8f1b1afc37492ca8ec729844c0893313be25ec51847619e2223423aec3df0f0d1cb61b384da8e47151449a46dfa2e207fc114442b864610aa36ec73f25b500067638f0300011ade0af8be51ad6) (ReplayFast.packedGroup 6 0x4d45ad4309856a1bd445588ad113a225418493cb1741045e1a6801f05f604bc28b811706f6356a08bc01f05f60d340978517024a04ac97080a5022d145e28b80230b2314f420c86350b21145e20a8e6f0d460fcca6a85170fbf217c0d5434d803e0bec18f834c84e3201444d827126e621ea1a6c01f13a6056409780670fbe1b6401186590ec60d323efc01f13a60564033812f024a0bec22c80230c6a196420c86410cc61cfc9cd445980ce18bc20a8e6f02621a8c22c877a803f007c17f40a9804618d405480808f6f0c8c01187b6874f07645a34297864607dc34e864f052e20bc70e83a68c9f1a7473a92ef0b4216de30a84070165168642f8e1d1d99130e42f84c31d9915e62bc8c85183a360416e873f103d15e62bc8b47199e30ac46d8cd28af30b4c15d84fd9c1a13a226ec58b181110de6ce858b1af5101e16984dc87a70aec70743bd886e29ea0eccbb5199e32d461582dd0e96189498e8e7a81530acc1de81c92a1e168463f402996261824586401f803e00a405483430f220c8c0bc81d90046079e31a887301020c8c01187d10c2a079c1decc7711ee37320f3c1c90b1616846ce408196562ce45a3808116fd076636c81e682f30404059cb0715e6162c574401f83ce00a436490f3005202a40f384fd0fbe1b641a18615016602349798031005e007c08bc8971ab502ce01480a903ce13f43ef86d90c6a02946ad86970dc2011c9698303040a0834113889702f202cc08b80790b61045e2d4816109e649142bc85c70392175c701887e816705740f38373041a00a4054883909fa1f7c1a1831502a6076423e92e9022e05aca8c923701661ef401785b701f64324203864f1a522f243f08c3e822f089c1068205022e171c35784b9112e4a8c79483d3077a103a44bc6af112d20f66048dc90fc231da29ec023113e2aec29e8a7a907302a41a184fd160e2aec5498aa50ee60dbc96d873f24f22ba23efc6c91e11079e01480a903ce168a3d2c7a5199632a45da8ccf196a30ac29982dd0e961dcc3c547a586461e9420f86df074e1da40fc82bb1672543c5bf47a58ee6386c15d865f85662cda2d1c3430b46184493c83230c2a1fd43b988831176107c40988890f32531473d8b2a8c232c1c5868abb154a039c30845a38d3a217c3b288c30b461cec1a182d324f2220c192855d1c360aec15a8b2c8b47217c3b288c30e7649e41928a9f1532162c54d41e7805202a40f38343004618d43c88419079a164639f8883112613a42abc023176a333c9e58cd289d3008c31a86df0ed20724274949687d72c1c5798591159d079e014862f0d86079c009c48700261e343f641e7805202a41a183eb0f22079c28bc3cd05a6145c0fb8e7509ba135e6548b471856327466a873f056a1dcc26b451785a639bc1be861509bb07f415d84dd0392464c1a084fb0a1f162c69e44dd96fe30246e488f11a910f3641c8aba83cf00a4054885f0f2206ae3b288c50e760d643b988ba8153168c1a186050bda172493c80a90db2008c0d9850f0a2e155c95283cd0a3a455c20282a70d42410479290471eb613740d581e6879b17241b941b38b921e92054d2790b9217b41a180a9079a06cc1ee9011001d0f76011841900461eac1ee8635065516ee40885ba879b1a7493c85eb0b9217b419d8067018e1cbc0ae83cd2936529491b890d08cd02a605489d30a0717242f685eb0676019c06386190e5e0f34285865f293502a636187d680530d0c01480a90fbe0cfc36c80230a0601d419187b7907a21cc99887b7197e2ed46678cb51856331c3a588cb8c4a0ed23dbc0230cc61edc0fc93b30f25140e011800f0d424b4c96788cb15762ed466785031969232e33188a305661e4c46588f72a1e072439e862091ef37243328dc2919731fc5d08c610a07104c28148a3960e1644579433f8db2008c24e8659067e198c39e80450a4610da3efc02903da0d0c01480a90db2008c32c8663086e1f7c43480d58f26189c0fc82b3009a035462347df868600a405486d900461d8c71f85cf06321cbc35086e3105902a601487df0db202a43fb88499ab6134634b86e109a11e4e3c98c828f6f2bf45838af30bb21eda054c7df00521b6405486938baa0dca054c34300461d8c03780a906060814349443795fa2c4c5798a93154a212456e40a98046196433183d5086e02a401188a2815331b46238c61190631dc0548c3e91470acc3c982411ede30245e48bd717e602a45ff47938f26306a3efc9d30fbd21de3c98c828f6f2bf45748a930f6e2a923efc02909fa0d0c36c87630cb23b941a6c6630d560d3201ec4bf1cea00f225fc6c925c2513c115803d8cc60acc47780a10f720b743c984bf0fbe00f23dccbc90b1a2fca3c9cdbb11d6376a050cc7f174231b46238c83042e11dc0498fe301423b72355c6c90a3a1a5c38793150dc244a48c785a88cc7214453d434d8cb2057c29e82b311de1cfc99888bd0eea421c40288230de61f6c1d7871f0c521aac049907f187e0d34138453d96262ba45498aa504821cfc3b044fd8686062636c802280530d0c0c4802902be14f446987210a0e13f40078075064620f441c882f03f22142283c15f197e332c55d8b47176a333c65a8c2b0a6e1cf428344fd89fa2c546ee8b8d0ed216846ec44fd89fa198c33c93d117051c860af872119962aec5a38c9d0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0xf600982e90016001c173807d0a92226439b87310e6a02a432d87770d9e00f404487df24d60bdc1d8848f01e6074403c849681ab04d41de408980260ba4005800705ce01f42a487350e6e156a01ec00b0686004c174800b000e01f417385490e6a196c3bb873108f60e2c416400b802600f404481f705ea0be410689d301aa008c078884900150356a7e813881131b3c17482e70e6a1cc439b86570cb610041f683f30d8a1a3c86086a3011203044eb925d05c100f600987370e62366c174803d022e07dc17a81ff004603541b9821f0baa09940a4956b0bf9099617c8d5b113254244b18981062a0d5a10fc6c905d21cd478489010ec64cac25c84030a9a087a06ac02301aa002e2bc800a83ff045c0fb803d00260ba439a86d929fa1b0c3c684b9091607fc009811703630be417a823e822f00f400987350152045c0d881e9863a356a0d8c1170a7a008c093c40709f9045e011873501aa1b2432d84030ea61d8a06ac737019a172ca3e84032389033601183bd026a0bca054c2e905ce1cd439887370db239bc20a826507f61a8a01ec01305d2120c05482f9019a008c3b184b9007a173ca2f40cd81524bbc00982f503ee0ba424181850db21b0c94c87b710be045c42f82d3083d02a600984830e6a033401180a90ec60ef432c88990d92196c20184be8153004c0668483015200f2066c7350d86049c20a40a985d20b9c39b80a900461d8c48584030d4606c2054d4fd08061052031cda1183637346bf8ddb190636ec29988ca806b2c1c5878a93154a2bcc5748b1315fa18a429983b4803f12747664013806a004c06a801f05fa07dc03e8063019a02a436c87df0c6a07a2163c5331a790a3e5b482a1128634da122c3f91a9a374c6088b83012609120f4c323117a222c3f4929f0f3103e69248d6e815301540038125058d00d600f80d505fa01540fb8063019a03e405483231ad2083c0f487df051e00d431a83a711a24ecc44887d8851f0c8c0af88d3117610dc444929f0fd1062e25794a509561182054c0f9019a007c06a801305fa07dc03e8063109a02a40c5817903fa0e9c09288df06b610dc1848386831712740e140a9909a0bf402a862f051e02a408640f9819a035400982fd000e007c07c87fb0d3a24544f3815700f20b541db40f9819a018c00980d5003e0bf402a81f703160ec407c817903fa0e9c46f843706120d321d8c5d50ef21b0c1de8135074f36846e6858b1afd062e06680630fbd03e617e820500fa18bc20d80a98efa0ec407c83b2802703340098063031606241d3832302f21b6405487d0874f0c8c6658abb185632a43b983a6852f0acca87418b8026033403180d5052e0bf2009c0cd0316018c06a801f079a004a27ec0230c290f360958125014a1abc6ad831d058f081444b4013858e0f34009859089d30c24669440788321cfc27440138d9e18bc00943cd858e185416394d505a60f340fe8407057613f41bcc6c304560df431942c790be068c16981791d9a1dcc70783d30cbd062e031818b019a1844066818b00c60b1c1a2c6d910910bce0118c1b10ee334a163c063019a1a4c0c5428f8d9e53f4028857d097254120c5c0cd00c6007c08e818b0bf6129439f88ee8317018c1a240cd825e007a031c0d50f4a018c003807d05fa08640c585c90fba03320c5c7a501aa018c17e87fb043201f4003801f0316147416390b303aa016c147877f0c3d0b1ea3382f30be60b1c1bc418b80c601f406a81d500b6204449c4063803e018c033852d0675018e3d2801f025e20e473a87fb00c607b436c8023092621a41de86590cc60acc05087930cca1fe2031c839003e07dc09787a501aa1a74031818b0ba214420c5c7a729aa1324283818b0cc5018e097885100c621040114511924e14440ab85c10c3121463d394d5080a1324224483981aa0bf240fc2b720191e9606a801f0f4a01f417e8055040a001c09281d500b624e444b8811892e0e2c1c68805a6ca463a3d2c9d3003e04bc06a87a5007a0c067978067060248e4113949a807b008c31a87630cb20ef433188ef0e7e201432086ab265600f2402c2b3115d1e9636187d70db2007c06a82fd03ee1e9ca6a812f0f4a1ede0af85950316135e4288b468317057c2ca82d309ae0acc7748f871c1a062c36f459595d22b74073859514f51e9600f80d50d86049416994fd025604bc2be8741022e107e20f8765118220443858ecd07a61e82385cb45166e2e14a628b28883f3b340b68108822f045c0ecca6f0b1e29c208bc76511921e5441393930f423b3206ac01f05f6045c06a831f05f6056409781d9083e1b2c3bc85cd0c231b643db441f86460474169869d0fbe18443d285fa83b30c8c08e94d5083e06240ec808196721dcc04041d9823a535420f81790db2076210acc7f188e085461546b59b86072466541d9864621cc31a87d10152076220fc32305a61a743ef86150fea02cc05687730576020420f81f91f9d035608b801f05f60c7c06a468b87be34f21bdc1f906f61a2a28bc0931a89128610b847701263b721eec89327950dee73d8e2a81ab0564097806706f6128436c80230d6a21a41de80d50cc50dee097837b1082249c1ee800e86f71a7416987a729aa13241ce85070cc60adc3854117803e0bec18f8116869b2cac5c38b7f11d22d6a09ac6410ff218a41848b2b16fe) (ReplayFast.packedGroup 6 0x15a433441c389ba2fca0d0c78b1b6d062e066886f108a18942268bf317fe24a46044185819a4cbc6bd8d7317ca358c4658d6a8273217c947813882eb1b1c09a81c6827300d40098358826b08243f6841481ab240c104862f082a39bc1e186a304a215241fd83e9024a06fa01ac00b006a026e307805a806b026c01a88410026035436c80d900820334997815f06460e7409a8c170eba2f5a09ac15f05ba044c1ef91210c4a045e66791d70fb5044e64e8add01e70dbca4b40d991de32a206ac09b0026057c01a8323108231fc63d8c550ae6311a02dc00703aa016c1a1893907160e3416183d70be6187a04dc0351082004c26440358016210400982090c5e0f0c1288034811b0d0c4ab4035841239bc20a8903006a0ba436c803d8a921a8a01ac20924ea0bf409281590db21162009c025006a0b9c2ef803505b6002c11786c72532004c0af80cd003e00f4020873d00ee2fcc5ff8c170a6e24a431290e280ef033404d80cd01a9015e0668a9301e62bf2020cdb1161a374c60888eb199500f6066815f18fe31b46308c7b0a6e1e2a00fc08d18ed004e00586c72532004c00f803d0ee6070a01ec86d0b26010200fc85f003e00f402b401f90be007c544403580161b1c784800b045e1b1c94c803500ee0094044c73d02be0224046811317e62ffc29b80d882270334046809b01ab1cf40b980f5199e035465a40f583921f3a079c73d161e2bcc06ac625046d026e16e8db7197e2bf410b836f03920efa046ccc71b562c1c0b9883c811331fc312812f060607dc10140779b622c3463d8dd3182205cc87a87e1199500d60058013004a217c39d86c7253200d4873886c80c70c9446140578f3a2fd201ac85f006a00f42c9928f0083315c62e877122b100f642f873b007a1dcc16e804100ae330c6568625042e14dc39589ef0f2e15ac189405786de1d9446181730f3d010665b85c31b4900f63ce8c62806b007c2c98aad08122a6a00fc73b15ea2a7c5768b0125fa1dc429b84948027002c11786c7253200940098035003e300201ac0350b2632bc62d85c31b2900d66608dbf0b8631ba00fc59317d5004e577859315fd002e009873705b61cc4174800b007a001c03e80890082015c012808d0646007c1a1847b06da00d404d80cd00c62da45bd8b2b16722dbc03b8b7e819b03345f98749182d03363a5874d1b39018e997849d00c6189c450878f10e2221473d884518fd026e6e18d991b6217640ba4035961e2a4c3a58034811b001c2e6833721e60d4c34e84b1294a12b4230401f90be004c01e80410016001c02b801e80ef17643d7405785ce1cd436c821d23161a740c54041811200f403e800b00261cdc3988d9b05ce01dc020805704c2026c1a1847b01aa0e2c34e80b3011a3c5c8878fd2811b0c8c31a81f725de02bc1224041811201dc005801305b6057c02087b5077a1cf404d808d06f607e4442888f100e1e64147862526621e3c38f83a6811b02345bd404180ee022401e807d000e002c00987370e62366c36c869d0dce026c0598343008101de044803d0026033403b87de81e350b40bc40d588f60e3437088470d4d01de03e800710d6471202bc089007a01f4003800b00260ba417387350e621cdc36c86e7050a1a74a52848b00660d0c03b882500ae1192066c85f0016045404dc0250079010641286a700820be47e980f51e2d022601e807d00261cc404d847b07160e3430e8088815322dc1ee409b868600f2046cb6916b6061c5c5408992722014148404185d21cc439b830500821fec33f922e807b002c0098737011200f4011808d013617341cb947d0c7203ca04dc0130e6e1cc46cd800b011200f4046809b2402184204dc02305ce098439b842f013617341cb947d0c72101c29e409b8046229c39e842f0d3a18d44728663105e234c46b81f910ea2a944948af2811b02240f6801305d2120c0c2803d0016008c173826101121cdc3988d9b05a61a743d5850711ca1cf4331809b0d6e0e7415b888d02e63e2201ec0890016004c17387350db2014410e808d090e18e419180a90fbe00f2054c8410113002c00980890152008c06680d50dc203c4079c53d0646079a078c2e90e6e172c1a9812f1e390356066808900160cfa066c0890152008c31a800b114e033439e832b11a2454c1d783df0f2210a2054c0890016004c39b87311b360ba439a86d905a61a740548285011a035407980f10c9e3c5c05940f381aa1a742d040f185ce068206ac2f70b4502a604486d90016130c39088d28113002c00984830112008c3da8659077a198c17982b303f2013410a40898026120c00582e70e6e1b6412d82d30d3a022405485070cc6035471f881f0739035617c94d5000902a604d800b0026120c264409b80261cdc0978e3e8113002c00986d90d3a120c17b83190646132401ec50702be0e749cd86628017004c17482e70e62002c003807d1132152401e82f5041a12e423d838b011204e437780bf013607c2044c00b00261cc403e803d05ea11ec1c682e909720be400382e70a92226439b8089015203c451383a7093e035403c80f281e302a4005885f004a06aa054c00b00fa004c398803d05ea11ec08982f91399022601e801305ea0be4005873100fa11ec1c6838b05d212e400387350d861e340e5877909161e04044823f0ba9022603e83d708dd)) (q (ReplayFast.packedGroup 6 0x1bac2488dd718f636c46a68a4f02e611dc6fe8f9b0d3606d435242378a761ca44aa411385ba1cf40898cb519a632fc3a6862702e614dc9c6421f8e7a002c00986e520e2087c5f9861317fe1d445eb421f80161b9431a873d1176222446885cf05ba087c00381b514c2285c3a6865c843f0b7439e8635043e1d3457980f31969087e31a873d0eea208c45d888911a2173c10f865d0de5087e39e8cd3197e189c83f85371969087655d87e715f9082e31a8c8318da311c0eac4770e7a485202bc05703aa1d7c948835883ab002c09c800703aa3cbc2fa801483ab002c00986e5093a04e402b805b03aa27ec2c78a1283ab0d0c0ea83b7056253d208ac7470229075e3469488811b220c455808c83970c8c31a8b1315262a945798ae9161a049e31382dd234102363ab890f0dea0744742407d960e2bcc0c58afc8027004c03e800700161d5c1a1847b071a243c03c81d11cb900562f6885503ae1a62009c00b0db6004c005808d02720054093853c83171764498418782262f5a09cc6e500450236009800b0eae0cec16986e500461d5c12f81bb01360234054cb8d190a377c66a8dbd048205cc1598f80811b008c20c873f013618d40468b47165603cc59c408d8046106439f809b0c6a0b4c15a939b010330ac669808d197d004e00586db004a004a03ac62703f2080a009c791002501163a9862d08061f22009c013002a015c31a800b025e02a409c88a70e7a23448a984990102003c03a80450cb20ebc15d8f04810318d439e88bd0fe2222c04082b503f22204a1e9284827302a409782d30c6a1fdc32c86410576031c528877725f5031e292827f1c2902a609783bd0fee01d4451800e8027002c2e7801300161d5c00a825f0b9e1bac02b87890376026c054812f018e167c2b184ed03a61bb40698a6514c224cc4d08e27149d02a600587570f12173c375801500ae1bb43fb812f018e158c2cf84ed03a61d8c069409b85a629ec5898aa501ce2bf4046c24102e63e0202bc139002b1b940054013800e01f40da400b80160054307801305961b8402b407795ba2bf45868b13030e2ba202bc34307c100de31386291611004e01b809b00ae072c00580370136015c04687f50026082c19180cd0c6a01dc16e818b0da643cc99787e90c4e02a43cc418b864603340c581f084170c8c06686351afe375c6418da11836376c31285330c7d06ae48c83352795026e02b885f006e06aa046c015000e02340054077806e05e402bc00b0136005601b80130016008c02b821d0396002c009803700ae087401180150d72036400f820b0fd201dc2c58c608417002c009803700ae087442480158046082c3fa801506de1852105c20b1ab5087601180cd0c6a41c44a280d9265e1cfc04482f3043a010410f8ba117ae2ffc0b9938529e1087e313873f019a085411b82dd043e2284667881d0fb508de1ef862718fe318463682171f623dac44285690d05087601180cd265e036439f808905e61b3431a820925c2513c105822b0f72085410e821f1b3a1634694421f85ba1cfc314844d1142204c43894c50cd632fa10ecc7f18c231b461f821708ee0f642098fef28163fca10acc471aa632744758d448113008c31a8b13161e2a4c5528abb15fa18a416e81730e56208c3d140578026008c0668635006e002c02b8089042a0c8c0b88883112622ac2ab821d27ae307210ec0230c6a07ec0c24215804602243688209038a072c0ffc0230c6a06140ff873f195236046b98341057611e20ffc88311a220c4449915329c2155a0e2c903123e04ac09282990fd60d6a0c2cc550e7e0852044c0cd0c6a2c4c5878a93154a2bcc574862905ba14cc39f907e80af00dc009800b20e2140c01180cd0c6a0364997873f00ae0bcc08b862901122fcc5d08bd709362ffa044c08905ba085c31488b4811307fc63f405780462c4c5878a9306a22a9201bc025001600dc47685cb0d9a4a640c280cd002618d4117801f00ae0bcc020873d0112189c16d81c500ee2fcc9268bfe838b31fc5d08c6118da14dc4714041808231ea02bcaa500ae2c3201bc013030a002c0e28025006d07c66eb8dd91b86374c60888e91a9900de11780cd006e05c410e8ba1183a07c45da421d82e21cf431a821503f71cf444188bb102620c444988890aae25ac0fd42158c6a31fc64181ff8aee4f2a0b8c17118f500de1178b07122200a45528b0d00ae0f542e5812f006d0716012800b045e1a740e241f185760ca20e2c00b045e04bc18c81c483cf08ac73a94d2837f085c1859497199d05c66eb8dd3182219e40b84185802604e60128022806b189c23983a280271b6400940158ee6033419182dd002a05e401a806307be1e647d885bb1109018e2878d48806b35cc96d8ca8802b2c346e986b5002a332a009c00b0d8e00d43eb801302720c8c03180cd030a1fa40df81cb83862f920dfc6c70fae05e435c818b85ba1dcc0c582dd0ee635ec6b18625042e1f9483f88130ace0c4a0c5c8bd11161e64312878b0dee0b1a0c2c00b0d8e00d43eb80130fea018e009800b006a1b1c3eb813906461d7c1ac80631ecd04e63638903041204d420a8e6f0d460fec1f48311037e09440928548806b004c00580350db205d409c832302be1fd43f48179030a070c16e80cd265e062c44981a103961e2c21b41cb9b92364c312821713de) (q (ReplayFast.packedGroup 6 0x16e005801300ae205c00a842d026a007c0af80410e7a1dd402e882300d60aeca874057802a004c0058057176a2aec02d86d10412035403d861703fd016e00a8057199e30ac3b9800b199610ac0f7878680af0054009800b00ae0aec02d86d10412035430b863500f607fc5f28bd718121cfc782407b8412252c351826a80b70aec02d8c1717422f5c60887730e7a4a142b984fb17ca251c604405b8576016c06e801f02be010410a84fb0bcd016e909894703720db4191815f210d015e00a801300162c3c5498aa515ba0dbc16e80570da2082406a8b130c520afc11e828b050e03bca114057954a1dcc5878b0d0e7a23442b9915315d21eec10e4015802a002c02b805b1dde1a4460a405b82121eec2ae4057837204842da4015802a01ec005805b00ae1dcc262405b8f761e8402bc73b117623147b392fd1761005600a807b0046004c00582bb00ae10b409a869d243e13dc3b887731c362e5c73b805a80af01ec005805709ee037426f40d58026002c06e80d480af005415d80230026002c3ac85390f76366c06a869d020e015c3b994f480af015c5cb41078e763d9c46288bb00b71dc43b98e09042e319a00ac07b0046002c00a842d243e016c3b98116802b002c08380dd0046004c06a8014820f1cec00587bb00b61dcc77788bb26822a3203dc01300461b1c39d800b0eb2159430292130bde251c0dc90710dd244740dd80d5017606640de869d05ae076c3c2801500f61e847778baf174a2e9c2b98bb080f70aec7a5901f1f12406c08385a50bc2388c09b40158e7604545468a83150e2a2c54087710ae5004e00580130c2e008c00a8b8d183a321458a8cd50ed2377c159861a802b002c00986170046049c00a8ccf09d22d1a00ac00b0026185c0118127080e487c00980230016185c09382d3080e1eec00f87630e4217e409787670105004e009801500f608a46ee8c1d190a2c5466a87690fc501ee00a80130016049c03d842d003e057c26b82b5030e30ac65f8173022632a439f80110c0e4a120c3c013002a002c03d842d030e002c90f807b802a004c09382d300f630ac6678cc7168e2ed464e8773042e0ad427d92850e7a38141bc8cca80f7004c00a800b00f603740c3c01f01b2057c0e4873f0dbd01ee009801500161eec03d8721003d049e1698b0715262a940738abb06de07243058e01062e384200ac013002a049c39d8187106622ec3b98c75166e219c61441878e76231440a92fd0e16371c63e82971999049e55c8aa3160a102454840158016037400a8013001613c4093807b09ed049e39d88bb118a3d9c766871b0e86233410181f91649005600580dd0026016c3b980150226045e77787fe8227487c00540158026005402d87730016045c03d8113127d045e39d805b0ee61dd441188bb1112044c53e8ab5156220ac5548ab305ba099a089c73b110622ac8318eef151213ec540407b8a7218bca7e82a9240e06c420a405b953a015e3b884a8802b29ac5338a69081229d2009c00b0372004c47a800b128e06e406c873f02be484c3ac81bb06da4b4c169801509ae0ad408b939b18562ed465f821702e63dea00ac15f14f64b0c55d40138016004c3b9805709e6005400987730e7637e202bc7590bde1ef430f401582423b32009d21306da004c63e8b37154630a497e915f26e9004e0dc80130ee21e846338a9d06922e5a009c73b117623140098f67162e2e3c15994f480271cec534939b1529002e00586db00ae005403d805b0026002c3ab8113000e075c35c86e50c6a072c0fe83a706461fa431388bb0406182440a81f7119e049c052858b06860c7c5f2834108f60b6c3a6928506da08c418741278d16358a089c057002a01ec005811306461b9431a81cb00ba1dd441b812719aa08a43b483a0824f18d41918187036a32a46658bb5024e32d20dac3230576543c03e4113802a01ec0098113001501f65838c09198e35cc39f80f280f71e4402d405d954a31dc6428c7b185607242f1405b8016004c02b801500b61fd4997805d000e075c19187e90dca01f4313807b1b7a30746d18dcf0e9a0ed203dd32f0dca01f40af807b0da6062e39288bc80fb36846dd818b1b9901ee997807b074e3994a0184770316352203dcd8b1b56162c6b5405d8016004c02b801500b61fd4997815f00f6044c19188d1094a01f487681b501e605cc02e411383ae356a035c21d1525016e02b800b00261b9400a805b004a08bc035873d02be1dd4468882321da12642f88112830f036c66941138e7a044c0c380db036a05cc83687a308a106d657e80f317fd036e58980f3183501ae6e18c111b6200940b980f51995016e02b800b00261b94117815f190631b463d81d50be2311a00ac013001641c4372805b1e5e17b43b58699000e147c00a405b80d6015c005801320e21b9404b8323041606d410f80db046e41c44ef805a846f1b94838932f012e0c8c30483df0c7a35aa10fc635114a044c45d87751112208c42586f329e2061a105c635190631b462381d518f506d600580130dca41c403580970646015c34d8a4f00b5025ea4486d10412075c771892d2706531c1458311012e0a52035c00b0026015c83886e5045e173c11b81b50eae082c012821f14ca36f460e8da304520ee40b9853700d5087e0099071001608dc10f411382262ed20dac7570376) (ReplayFast.packedGroup 6 0x1a5c96980470026090402d8c1717ae51ac5ff405b842a024c7608ed902e601d2028c4d70e7e21849bc805109ae175c473878280a321849bd8241042a014465f81c905660882028c1730b5900fe0128023000e002c07187590a7204bc6cd803f0182030c0b783151302258c1cc8356807f002c0978a5507aa17e429c800701c60094011803f0082014400785a710d60f9c31587230e2e00ca028c02310c61ff201fc0830c9a0aa2012c6d9000d0066314874b042e032c73d4013804630ac59c8aa505660282003c00b0026001c00c91f7004a10948d2805b06460d0c723803f0116021c0b7864912e6132c79886d30e6e0a2417f82b1023a1554a7a8a4113f609b4516403f8016004c0038025084a016c00c91f71c8e0d0c8d283230dd61d6423d86a706da0e3428a807903a2118c1db816707aa0fd41f282c302661a3c372831f093a07dc01f90bf050500fe372849d011a113c7b68c0f27663062012c00b0026001c00c91f70eb2183c00a80510686079c23d836d071a0e2c28280250d3a0c8c3ac81bb00ba1dcc035803f0102305c6088c0917fe09b42a9890881031a740408dc91b6e05cc3d786071f39020616e87730d3a1d2c04082171efe05cc6d881a10a9e2422040cb0d0a522bf203ac2171b6d00fe01f8d7a80d71dcc27b405d80ba183c63f8aa5174231dc10b8ff90c0e18347fd8fa903a20e1202ec05d03c21664638405d9532313c2ed8b92804b0064009800b0eb2183c1a1847b0716001c1c6850500a21b3c1f9806b004a317c10686d70c624e841e4847f0eaa015e03c846280a310b402e403f97ca2ba44e78d6a804b004c003801907e62134005860f002a47dc3178175082a0144106868f0d750066009800b00ae00fc012801880bf2454a9083028033001c212805b0dd60d0c4128e470baa1de402f8019005605bc324840d1e62118c39b831f05fe0a040ab94c080bf001c2128e470dd60d0c3ac86a703a20edc16486e50399016e2f7801502de1602012c025002500fe00580130c1e015c34e8025002a001c1a1805b0dce17fc27784e50bba118401f846880b71d6441286a700f20744235940d122a05a202bc013000e002c3ac805700d60704115860f004a016c02e94c70baa06ec771805f00ea02046ee8ddf1b7a2e3460e8c85042e05cc388408180ea020460b8c1b06122caa040c075030a020431a8097069a0c2415a82411af609c439f88bc812f35fc6aa8b8b0e7e13ec9bf40819b9a37246a48dab00fb11dc0d540758c6a2c3c5498aa516262ba457e871914f61d2c314873f0a6a02d202fc0130016001c03581c100bd01ae1738205063d017e005801300ae183c012805b00ba127427b405d8eb215042fb8783055e1bbc27784eb29b9016e00387590d8618bc3bc85d50a8217dc903878305ce0ba407081650a92083420a4057a42600544819508802b484c1c682af000e0f5c1d486fe8027004c02b800b002a30746428cd50b8a373c07a816b02e603a46de401380ae004c02d813919a9016e02b80130016016c37280230c6a377c1148c851aae376439e862725b6373c4a381b91b0220246de405b80ae004c00586e5004618d41148c1d190a016c6e792db01ea1cfc0b581731b0252546de405b80ae002c00986e500462c543ac89470372025c0dd82d304be02a202bc013002a015c372863500b6017455d8cd319961cf403a88bd10ba2d1a02ec05b002a015c00580130dca18d406a805d243e0c8c44187751156208c9eb8a9300d615b43d1405b8016004c02b86e5002a016c6698ccb193a18241ea83df278632a202dc057002a002c00986e50c6a016c02e805f064622ec06d888900fa03cc5eb8c1129e22f9203ec77510460374035405f8016004c00a805700b61b9406e805f0e7a1ad4310405f8c6a017429c88bb01b61a6c444898512ed016e4a381b90dca0c8c24e869b11061dd446888ab10462244379940727ae0ab202bc0130016016c02b91a5020e17148244057802a015c02d89a10c6a004c0058c9d00be331c27d807d284a32a40e088dd0d1a069c39f802d040a2d1c253821280fb017c00a805b1342015c009862d00160aa41498abb018e01ee15a8b4680bf005402d8abb00ae004c0058759128e06e404b81bb04be0b4c5a382b50101016e00a80570c6a004c316800b0eb2016c15d80ef234a01ec08384070412017c48f890307aa0fb408e811f10521c9c39c853110ca01f41678f8b01ea1cfc16041078c5a27cc7bc82f9267101ee0059213128e0db4838807a81df016c15d801500ae18d4009862d001603bc08388dd0da2082402f890304fe0aa437d9285115622cc39f881b106e10ea083c2bb080e031e16986350c5a4ce417381c1018d03be009800b2426251c1b6809700f718d4843873f0831016e00a801300b6469456780d5024e2c1c104857100f503562e2800a80b7015c00a8911002618b4005805b024e2c1c46e820900be2b3c154807b8b2e2ba202dc0130016251c04b853c80af1b9400940158272004e0058015002608a46ee8c1d190a2c5466a82170e961f8416e81731b7a06e43b483be80270054009800b00ae071402d8ccb1856333c5da8abb0e7a1dcc312874b05ba41fc0fd842d243e32fc29a8ca880b7002c00a801300ae205c0e286d300b618d402e807b02e21cf40c580da80f72c4c586873d0315)))) (q (q (ReplayFast.packedGroup 6 0x2d489494570db2435424882df0302081435590d726ba10cc84d8363072219840608703087903066738bc916ae34a468884a11a5902d693782e50db2435405a83632a3a02141c8866120ce028205ad26f01170794045406f81020224003926f03ee007c17291c7014e01bc1589129016a0da41b1808502d606041b6802f107e4d8405d908710621c54400886f018209d404985171a7a45946a440b5800e007c037926f03ca1b649ae406f800e471c00f80a7011249bc9778e7505ca02d41b483632a3a021483386c900de028440787010a4e03dc04a40c197162dec8368b5a81774dd41d081c916fd02d6003801f24de079436c808b8dc60972044c00724de4bbc0fb801f05ca471c0408a7b15fa2b7455d8af3161e024c0448b07014e2ba404583692a3a02140c086ab005e435c2188acf07b2104c77a40a1881e192c8fe408b95d229ec5878af303ee471c11e8273100622242c68acf0d564a7c58640898a6e07242ec819302d60da41b2823d06da09cc9f083a08103062400f405ba306058200fc00705ca0b4c00f84d9025e535411e82a500b601d4045808103ee0bec044408b993a333c66a8bb511e62d1a044c5011c1a383c3ba90750fe62e1c82a8b2a8103001c00f812f05ca136411e805b00ea0a941698061088a021c12a850100821cfc9b0908706da21f2020cd6b008234da030c12b024a471c12c8061006501d653d8ae915fa2b74073873f0ee2109a02dc2e509b20a9411e812b024a04bc16991c700460964019805b00c20bec0fb885f05a6022c42f873b0eca230c46488c50fe201d42368771110501d639d83d3117501868e3812502560d1c861815b1aa21a7435186c307d2196a02dd1c700460964019885f047a020402d82d300c1016e42f80230d3a1a8c1f4841503ee3ed440081d920ae0544139401f85a6001c172926f03ee39d4977801f00ea081402d843f21aa008c8c1818126c200bc2498089010e027e280806d047a025e1b1836d011b386484340878046021a044c2d30e3229ec56e80e7140d01d600f800724de4bbc73a81f705a60b9410c807500fa021411e806d254a55ac1b2408585ca0da4a8e82de80fb0b4c53d8add01ce024c776407583ee0b4c42f8ecd0ee2386c0d48b7315ee32e2035ce091c3608d46f24061904e3b340ec82b71c35016e030805b0d86071a030c05b003e1b0c3178655000e49bc10281eb03ee515417291c700c2105c1fb94730e724b3c292883f0e8208f4035836d06be51dc0aa88b10286235476683eb011234ba035d26f25de39d40fb82d31cbe248c0b5806b00da0faa035c73b0eca230c03a905d0eca23243f888c31002149416980850576077482b84b3203208ec220871c80b7007c361862f0caa001c17291c72532016c3978a2102620d9c08c86e706ca00241c9878100f9016e00386c32532007c317926f25de39d40fb82d305ca1ce43a0877d1cbe20840359183047a016c036c06d193a333c5da8b47012625b2036c06d171a30746ee82b3042e3f92036c2bb1e96386c7f28e1920ea06fc595406ba4de4bbc0fb834b1cbe20840b59183047a01ac036808b8d661cec3b288c3118a20049be809f167d01b603582d30eca23243f8806d010b1e74236406d8eca23243f888c310de200415d81dd00da415c7a58f1f1dda403c11d88e1010a4ccc081829b0616035c09d85aa80d701ac040caad0b1e2aaa035c765104e230c400905703b1007e003926f05ca1a743258205003e1ce4035843f20ce4352035c007238e0b9434e81eb24de0814325801f0e720204a2a819f0ca61944351806b038d022615d839f106220d4400879520ae10e2008c5d9002101d63e988830ee22abc5698a7326762bd2035c06b00ea0582040d2a51f820d9200fc69d000e49bc328872f0e0e007c0e3406d83ba415c47093330b5d007e003945524de1a743978707040a194c32886a325de07dc16982e5238e1de4040843f21aa008c8c1917f265e016c017849301120584036845f0c3e175c00f808b171a377c66a8d571b7a0acc775408b8046016c9b0808705763b540cb4089aada1202043cccf19a62ed40d58083993a334c23b8cbe810301ac03a8161254a0da41b2825707261dfc03ec3d70c3d01d603c845f06ee011a035c1cf03a612042c3867080cb0d94193878280bb1df41b2405b95fa1dc42ca4051a17648c2023c6e909b501065f28d7b00fa35fa01fc89d11061cfc3898d7f05421ab2012c6bb0605007e6b58d7b1a6e0f8c6bf4013962a2b745838afd15e604b4589400b92ae1a8c03240078016001c00f80dd0025007e37094ef053a0d0c05d88468027001c36d80070016038c0128023093a007c009921f01b2011c179803f09a2010439f805100b62ffc13685530c11016e16e873f064a2344409915300b614d40b988e30f46333a02dccbf298a36da028cc7f17423b544498558807f0094011800b0026487c06c800701c6007c01f80510b2e003a028d0a50d961b8408f8903123e08240958125029e0a6426087cd051a18042c040478e7e008c5878a9315fa1d2c29a8088807f008c06c801f093a14f417984d7007e4dec39f82410ec251bc2d9403f8e7e148c6154013800e002c07180250046007c24e875903761b84248803f01b2175439f88ed0f7e14f417984d700a2004c02090bd06f5004e01184d705e6) (q (ReplayFast.packedGroup 6 0x49bc172805d0e72029c83385b907261e0a053d1c705ca0da41b282570726141402b802f017d015e10283db00ad017693782e5238e1cbc04a825700ba029c017813d0a0a02feab6805780ae011a053d1830c5e540c25c8181090a06bc176845702c10176172805c812b1df41b140778026274c00f806587e6356a00fc00724de004c8e387f7010a07946b483ff0359004e00f86db000e0b9400f875700ee004c04482f1003a245c26c82a5238e025403288a909a50196009809503ee001c00f807705e2007417287570112136412686e50046471c35286eb016a20b4482806501a61e043784095800e007c03b86e500460b943ab801301120bc400e891709b20934152823d238e430c0ad8125025600cc3d6922b0d121a943758463049645d414687770336024e1d3892b0fd1007617291c7003a04a43ea40898da20824316822f021a214a009c01f0db6001c00f80770dca008c172927524de081c49d80890026024c01181f70169024e3ab809d24de0b948e386eb120a0d9c06981d301260f5c03c84208127003c153836b1f763c94049818f1df1004e93782070402471c0cf855f24de080410391c7033e0b943ea813d11f649d4372875707aa244c009857b0eee0d9c37586810c06034c18d807908d214bc04a80fd01d60a2204ad26f04f609dc04a4089800e007c03b86e500460b9493a926f040e07dc3ab91c70d4a022404e80a7016b0e9c9d987e8815f0d5451c40a78dd624141b380d307ae074c03c816108c652b4337409d85ca471c486805f078a1542044c2e524de081c10091c7033e19b2043d0bf1bad01de00f800705ca01dc26c804901072504040c00705ca1d5c8e3885b024a04ac3d68739216600c4372844480931d5c00382e50c5a012439c885b08864d4420a844480ef007c031c00724de001c024808503ca1b9402dc2e501824cfa024c0070eae0b9431682050e721b94020d33f087e419a00fc00705ca471c00f88c700921364097812505e20a9412980330046010447685d500b6018c03b86a1001e4b3c1539041074a021c04190430dc242aa03bc4d9049a14741bb826906ca1e04378861f01a6055c20e846280c7101448b851d06ee09a402e405b825e23b42ea86cd024a231c17291c704120a6431b86572186214c0ac805b0e1a0ddc30f85f30589016e3e084bb0ef50106024812f003e001c17284d904a6008c99782f1118e471c0928033049a0a9408e805b0d3a01dc0208083010207c41d382d900c5020634e812f05ca13648e3887d07260d7c040844907ae1184235841d00f2034a041ce0b29ee1aa46a84081872604bc17291c7080a245c1e083d70efe11a40ab861e80b71b4410482990c6e0fa426a4049800e007c46391c724de080402488ed010217540cf805b0abe49bc10088c7238e23b42ea819f0d9a0b9493a80830dc20f9c2f280330e1e04f429085b0810723b42ea86d905ca471ca5389130106179499e8e3481071b34387877d275a45b202dc00724de080446391c711da17540cf86d903ee0b9493a94550d42518c1f383d508ba00cc028813d01060eb402d8e348107001c36c802300521b34172877d06ca20840b5823d010635545eb8d53006a3532041d361217e36c46eb84770d610206003801f00921b6401182e524ea49bc8e380a70102020c0078405259e0a9c82080872656410a043d403082636dc9a78dda8107471c1c486e10bc9020600391c70092029c00f926f04020b9493a94550d4214741bb8083010e55b401780812455021e172851d06ee1b3424084630c3e01e40824083921a0c34040c18100b90126003926f03ee0b9400f9275010201242ea899d00464d8404180b31c5607c431282028093020400382e5003e49d434e926f040239d4a2a88c70112008c05a8077010e027402480af017e00bc20e80c700f2115427a837722d9031e235851f09ea0d948c18857030102fe4f3921b02ba115430f40af918e0b948e3846708c201e428584f5104205dc126803305da532204ec2a71fe202bc2198431017e033c017809d03020632057c00f054e4d8419181f7012641040c68243230602bca4b8f5b0616304205ac2e524ea243402f8405078201dc923926f28aa0b948e3824d04fa09dc13d80b508b6057403c83771086187a05ac46921220252044c2e524ea49bc46391c704a6265c3d8951d03020e44017890d0112003c2188093034a38dc83e843c8127382c42c843c81130f5cab684608103001c172801f24ea49bc10081f7118e471c47d819f01022614041c02326c2004c85f81f08103471c9378201118e23ec172927504a6265c36387b123060e4404088d91c6e0582040c28900df382c3338160803f001c172801f00de136409794d5054a020c2ea877906e64a2c06384450046430c018815902b6124c48a8081011244a4a2b92090e12180c21a834f03be16a468d40898baa1de437e8d50810701bc097800705ca136400f80cb088a00c40f290c325c205640ad891501061a84007843107dd020e28e835d0c3d02065748a7b15ba1c64586809307be3bda037c01f000e49bc73a92ef0112020406380cb265602d42ea806f193a333c5da8b470106024c10b8edc816b007c00391c7014e02d2065c6d9003d031e17283732516021486a81e5018310fc16f40b581020224003926f25de39d400f82e5238e) (ReplayFast.packedGroup 6 0xd60028011000e0b9401a89970d8e05f419e804f040e0102027c04f24dd00d6008833d000a001c00888bf05ca00d40fb893b04324bbc0a480590d82016c02e80630dca0b4c34e861500c202ca031c6e5006a001402e805b10be07dc3218ecc80c3140470d809e80bb016436086e9000e004445f91c703660f5c2f5405b8f22004202cc6d9000e00d400880050432010402587d71e1224ec172805902f2016c11e836306da1b9416983230d3a18540358501210d016e00880070fae001401a8f090432016445f814925de24ec0fb86e505a61a7403680b280b3001400887d7006a3c240fb87c503520af2020c00705ca471c9e38347008100d60028011000e0b94861926f10b605640ad806700b21b04169803506c60e44372869d045a016c6a880b280b70b4c34e822d1aa2040202cc007238e49bc0958125068e216c00882e500821b64169803480830d8c35f877d0b7900d6003926f2186056403382a50dca0102002c00705ca471c0088005044e0834104803521aa05f4357873924da025202bcb1315d22aec583876f0db900f61b18a2909e900d6008833d0db2001c002820d040a00448e3844b0d860b9478483cb006a24ec104820d014616da01ac007000a004417291c7044e18bc39c8209041a08143618f090e82112c080867702da35c2002c0070022471c861926f10b60564092812b00ce00144b086d105320c4412785491ab5001600391c724de430c09581250d5e00440ac806710b607a4003926f218600440ac806710b60014367801f0f86356a002c007238e0b9493790c3024a04ac357803500460b4c008815900ce056c42d80a302f200f4152836306da0e441168d5b0d1a0012024c50100f500160028b8b168e1dbc280808c807b0b4c6a88d5b0d1a008c2db40359cde10541be84cf0dca00f200ec1f7047a00da009c26f27c24dd2008c01d0db600440038013003a07b4900803505ca136436c802302f20124178823d00ae07dc0f69201006d015e01180cd240207b415291c72186056c092812b0066015c13c8d5b0a260f94001846280af1b2c3bc9201051a354425e84c11ab61e641d387e908c61894208847327f901260098007003a480400882e509b200d436c802303da08f402d803103ca430c040815b1ab60e9c3f485132ada4c8c41d4047824a04ac0194035803a004c90081ed10921b6400ec00705ca004426c82a50026471c01a80470eae0124178824d003a1aa409284d30f5248ac1e8839b098e1a944828504803b00d4003804700920044178801d0646004c369906f0dca008c9b082e509b209343ab82a5047a04748e390c302b2056c092812b0f5a00cc39c8131245602ac35286eb08c613cc28a917509ea0d940b581790322086c35a876921ba0dd2024c047006a001c172801101061362023c035000e0b9400884d9047a004c8e380470da60bc4129906f004601240fb8069006d012617284d9049a0bc434e82a5238e430c42d815b024a04ac01981791aa2356c83e83e508d5011e01a869d000e0b9400884d9054a004c169804700464d8402d81e52186216c0ad83231aa229ec58a939b1575011e16982a5000e2104a798d8905f601060308178806b004400382e5006a1d5c0448048806b001c0088013038a0b9426c801f03ca111412b82fb00aa1b3c8e381250dae0d6c1f684850d461de401a83930efa141402b40359cbe09a419391170f06131c22982ec803f1b3c8e3812502560d6c3578ff50d45004600886db0022001c00980630dca008c369906f24de081c100896103ee0b948e380470c2a1b940bc8065064624149b086eb0c060c6c1b690868023001c93782e50022007c36c8035000e49bc11e801300221b64011801f03ee48040f686d9006f0e9c05787e880532c4c01b82031619007e0038013002249bc17291c712c2081436c933f087e1344020918301160d8c1c8837f014243a484d81608023001c937801305ca00440e286d320de007c02c8029006b0da41b1951d0302419c017877d00a100a619180230d3a1b4c0fb823d04ee21e4014817900ba333c01a8cd280bb017403285531e3d019615d80de80bb404c15d81fc8053008c9b086d307aa021c02e8028806b2ed401a8cca80bb1e643f48035038501660098011000e49bc1038201238e011e2e9895c803f001c00980110da641bc0e2869d24de081c17291c704a6265c3d8951d017e05ac1b6839120ce188c31d956d003e01940bc80590da607dc1ea805d0fde20c4023828900ee0ac466790551769011e04c804680ef44141444065800e004c008825305ca54744cb906723c90176443886f0c8e370c6cc91651b61007eab6869d03ee479400f83d500b3356c2828460803f217c3b288c3110e191c3e24011800e49bc009801f0022021434e87fb03ca35a402d8059009621044f38d5a8023007c169800724de004c17289d30d9e081402e8023267e4d840b580651ab6004403b865502f21404793809680ef274c937820505ca4cfc0b5801126c2019421f8181005e460c02086cf03d60b4c32580a700ee1ce405e825d06c60db43bf8501210e1cfc70b8d6b1ac617646b940bd817a034419040bfaa3a025412440a78a2a117c7c18160802332d465f8ca90022331a03bc0a714f50176009862f00ee540c351805d000d029e58a8abb05722c1a02ec62f03d6))) (q (ReplayFast.packedGroup 6 0x540aa8042802b150c34e82030d6a25f40a98042802700043ac800705ca471c0098369002e15040be80150e4e139c8614015800e0b940008759002e150439c801306d205f40bd801500460d8c1b6800924de49e40fb8063238e07ac3574017800e05ec172801306c60e44a8e836900021d648e384d9010a460c833926f03d6009429f864b0c9a005c008c181005e460c3ac801100e601e41c240178a1220642c14015800e0b94009836307220da40bd800900021d648e3808f002a15040be842d125e1ce437283470c4618bc01d812b00be49bc0fb867f25de1b6421682d30d3a005c03e847500d6080a00bc4e109ee41e40358df31c3e154c571401585ca471c26c80170109004e0008759000e005400986e3003a498c93786db0e4e001c172800100261d3c3ac86e3003a498c937826906ca0db40bd800904ba00540ad814f02b207cc018885b054a08f48e38781004616044ec84110a1a0c74191805700d2007c0ef8b7f1b9a302400c8dc8803f1c0c10d88b912560e0a00ec6d9002700043ac800705ca00741af80130a8217dc2e387390d7a4bc2009c01d0f02004a00bc62f0049004e00e836d000e05ec00482d300021d6400a82a5047a008401190d326c249bc42d805702b2053c0ad821b0b0235443b48049002e10940389049210e004c70282331bc1005e003817b05a63544937800105ca005c351801f0846114ca6a80ff09e90086372800705ca00040478259003a1d648e380290e6615143b6812b03d649bc34e87a900960084235846708464b7427a80fb02c10086007802107dd00a600382e510160072010d2230e8900760038e5f00021d641b080010eb21e0a00ac2e5238e430ca2a805503ca043c6b4873909ce18bc085400980021d6400382e5238e484c2f783930012231c19d801102220da42f792130eb2094c127801509de48ac427867b0ed900564b8857e8013000400391c7002a00740718008803b15bc0004009800e000490983930bde1d64172800906d2004683391830b050026003800124260e4c17293f1238e17bc1af80090de20f5c39684f50c3e43548ec8153218500260008007238e0b944a380151e4e481c33e85d10eee4e8c909835f054a08f416985ef00221bac37284f50012008c86a933f0c3e01d49c180f71fa23542008c001000e471c33e85d10eee251c2f7921305ca1a8c4ec8a210b02003c02f834f07de03dc8dc4001800e05ec00880210d720002002cb130ede00a2000c021006e001c00888bf238e01640108001000e471c01b86cd28aa001401a803d008207dc02d8011117e356c2d880791cba00741238238806f001c0009455000a00d401e804103ee016c8e38021040e0044100830705ca00dc0928560806f008c0bc806d03e10006003802100021b3402082fb040e004445f82e5238e00dc1b492a500de0a2402cc2cd0b6100de0028035007a016c02081f7047a007601180368003010417d8005006a00f402d8007238e0084103801104020c1c172801d0eae158404e802f02fa046c3cd815300460bec172836904f600041b68e3503ee0162000cc9d1952332c1ef800080b3008c0bc806500b21dbc03d405987063b3a00ec03d00820bec0028035004607dc02d8179000e0b9434e861500ca00741b6839100b2236471b940f1c69016601186150646386ca4b81fc803b008c00e8820807b001c8e380210082081c0088201060e0b942f687d70b9208442df827d0066122401e40418042004435c8041000e49bc092812b0042004417291c700b21b34188824f06be00cc183877d0f020f442e34059800e01041c8836d000a00d442d926f0022430c0ac806702f20494095815b0042356c02c926f05ca471c3ab87ad122e111c12781f506fa48f202cc023064608b434e83a70c2a35443b793068083001c861926f0022208411e8005006a008c42d815900ce024a010c0350046001400880070082008402c81f700c201741b68063864601a4031805680bb001c0208011006a001402c8061117e08640a4882124c635a423e805500b901862e688bf238e17b403083910a321862030d26d104101660038041002217348ff800500420c8c01a8023218649bc0ac806702f201641b6806900c207e4031406197162d1c5c6876f292d01660088007000a0084861926f02b2019c01a8023104208f4049401785a6005a010c041000a001c00888bf05ca216c01d853b09fe08646b4875702920d8c3bf8f092402128c720869d095a12c425a94a514160bec0ca80208083001401a80230022001c172804103ee016c02c817900c2515402a8d6900ee0d8a030c005006a008c02081f700b6001c008805902f222fc10c814900c201de1b6807680f70c8c843861480ef0c8c031806980d2370a030c2fb00c22082036d3b3074d01a6665869f1bad018e9d9895b19a620c405d4061a4c635a423e805d8096058202cc8bf05ca1f5c36a926d06c60e4433081b28083010436d800705ca0aac020803500460014003926f10b60044861815900ce05e40ad8d5b00b2515c02e87050b51017600280350046001c42d926f218605640ad801100ce05e402c87030081016610d83a70fd2182430a81c9119d013e38080ff0b61010601a8023000a001c937811d10b60044861815900ce05e4a6a80ad00920c8c1d387e90ede4ecc94281f90161) (q (ReplayFast.packedGroup 6 0x1b6c000800b0dc60b8c19c875b000e25bc476812f024a04ac17e820925da0804196833107b6053436c800500061ae448b85e90d42118c3e5870d1331000e000875b05c60ce437192ed0662053409785d5001217a400186a08013110c1e38050800b00043ad82e320e2245c2f480050d41001e00d80010eb6001c0078ed300120dc427f832303ee05e400680b4801f1b64005400d834619dc3e28359056607e4a87804d01f10026003800b00021d6c171801b04321fec004854b0db20142004c3330001001e000800b0dc60ce43ad82e300360834976820505de001c0048333014a005a004c0070002002c36483330ef20d142ea400780021d6c171833900161b8c00d92ed06620bbc3648019025e05343eb8013000e1a5ca36400780161b2400d80190fae0004171875b041a0ce437192ed05de0814008906f29aa04bc0098331029a052c1ed832f000e192c35783ef0999001e39c8f07000e0022005c00106723b4c171800b001e03940a393df002a007434a82fd062a0034a48401d8016003c00080e5028e088c19c801d00360514107401d80020b8c005800f01ca3b4c0a3801506724aac0b1800d0d0e0c54a4840158bde1a12007c00b0002006c0078053002a25bc1008207025e0494052829e802b00043ad800b0036003c00a8ed300a607dc19c82e3003a006409591a7065a1b941b680b5064607f433b81a309c64b0a00ec0010eb6002c00d800f002a014c17192ab014a089a00ac12f09fe0114064400f8036002c0008ed30eb60b8c007896f04020824103812f024a005400e8225001a1b94131801f0bd208241e3952100fe1b4c986401f8f8e0ff200ec00112de0494103820106723b4c3ad82e3065a4c2c37283952892053400e86d3261a1eb437c8046803b00043ad82e306720cb41ca896f024a04bc103820904023b4c48b85e924560ff4269846b003a41f4a164015801619d4000800f12de04bc00a800b0dca127400d820903ee3b4c05a817903fa068c15d94f4802b006c00780010eb60b8c19c832d12de04bc005930b029a0e5410486a5065e41c448b8014803b244447e858f11f100563368673000e0eaa007c00105c60ce419781830036002c769875b003a3c84112800d0042006409781250256469c00f86e5002a004c85980070eee1b3c91594d50dd6034c007880d1ab5003e169819b03a6003c07f4021803a19d4005401d8036002c000875b05c60064097812b003e42cc221819d245600741cd401f85c64aac8e8401d8016000417183390eb60cb400c812f00361fec34687811ab60004769833905c60cbc0c1801b0eb60cb41ca92cb003204bc005930b0dca052c30f800f89e61274169800f0e7637e42cd40158c5a004c32a400f8136003c054400b80020ce41dd80010eb60b8c00580150d3a006c88881e3001a4bb42a380c301a204fc3d493b50bd10056005801b040a50c2005c00106723b4c3ad82e3065a0bbc1988395003204bc095814d00161a7400d801504020f6c2f483c72a421ea43699312802b00043ad82e306720cc40a6812b025e3b4c16987fb23a250b4859837102f1002e000875b05c60ce41988019029a04ac09782ef1da6002c16980150602006c10283db003a03c2008c6c30021007610280010eb60b8c32586a30ca6106c23180b7018a14ac2e6950c802b0004769833900160b4c3ad82e3066200640a6812b025e0cbc177817f065a0e5400d82052596004c1ed8015285a06dc23383ef0136227c5538a6d159a1cec9cd4015803204ac00083390eb60bbc171801b040a0f6c097801300160cb41ca92cb06620534197817f06da3b4c32586a30ca21ce42318011000e0f5c28280148037058c000401992de000200bc6af0835005624e82d3002a05e404884a501521cfc2464015893a1cec3ba81790cee02e40d140138c9a04c2008d4fd0ae9003e01f909680131c0c0274007804e00ac2a540058a3a118a001c51308c500060008759000e0b948e38013000615042fb80050e4e15fc9158644800b231c93782010eb20b948e381230f6600ca001c013000e0b948e3800306d20d8ca8e84d923060e440c0801b000a1b8436682c501a60a2404c806e800b001c17280010eb2004c001951d06d2419c39c862309b249bc0fb82d10302006c016836324ea0db48c18009238e0014011872326c20f3c00b8323040601a2002c00700060b4417284d906d2004ca8e80010eb2419c39c83630722460c00491c70dca00442c18161070a236407681a48007004c00480010eb2001c17291c7054a094c127824d000605ec463812f024a011c011810f0ac24e8c238922b078e18c42bf8e61070a09a41b2800f218607dc13d827704fa1de42ea84c70a3628cc34e942d0009003e0a780428007001c009824d049e094c00480010eb20b948e3926f24ea081c13d817b00464d84001874f0dc223b48b5800f078e1ea42a281410e463cc400b840a801f29542ea837f098d000e009800704a605ec011926f04f6081c1729275049a093c00480010eb2471c00a93df09f200cc39981411e621a94007801723da00642ff83850b0a007407b8381000616741519044803b05848b7803880331ccc3ac8588802f49d490f84b6802b001c172801324ea094c0bd802324de09dc10381f728aa093c152800900021d648e38723006600142a193a30c46) (ReplayFast.packedGroup 1 0x3b84000875b0672000c8e3838f2692430ca2a82eb268e3a240be81e302560a7c97c400380161b6c00083f10016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37521 : (runProg 6 (evenMask 217) (s37521,get4 s37521 0) p37521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 23] [57] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h52 h54 h64 h76 h84 h90 h94 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37521 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,(R Z7646 u28 28),(R u1 Z4 1)⟩,⟨(R u90 Z895 90),Z4590,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1757,Z5488,Z1757,Z1757⟩,⟨(R u127 Z2446 127),Z6305,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z5091 u84 84),Z1115,Z1115⟩,⟨Z1899,Z5581,Z1899,Z1899⟩,⟨(R u119 Z2656 119),(R (R Z6846 u28 28) u52 52),(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨Z387,(R Z4162 u84 84),Z387,Z387⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5173 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2055,Z5676,Z2055,Z2055⟩,⟨(R u119 Z2910 119),Z7046,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R Z647 u78 78),Z4416,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1581,Z5299,Z1581,Z1581⟩,⟨(R Z2237 u108 108),Z5786,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7332,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨Z943,Z4631,Z943,Z943⟩,⟨Z1794,Z5511,Z1794,Z1794⟩,⟨(R (R Z2506 u108 108) u128 128),Z6713,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R Z297 u78 78),Z3806,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5111 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5609,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2716 u84 84),Z6887,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u14 Z458 14),Z4216,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1377,Z5214,Z1377,Z1377⟩,⟨Z2075,Z5695,Z2075,Z2075⟩,⟨(R u57 Z2942 57),(R Z7130 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z714 7),Z4464,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5429,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5812,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3355,Z7400,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R Z7801 u52 52),(R u1 Z42 1)⟩,⟨Z1032,Z4664,Z1032,Z1032⟩,⟨Z1825,Z5534,Z1825,Z1825⟩,⟨Z2560,(R Z6762 u52 52),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,(R Z5129 u84 84),Z1207,Z1207⟩,⟨Z1968,Z5632,Z1968,Z1968⟩,⟨(R u126 Z2800 126),Z6920,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z523 76),Z4330,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u76 Z1430 76),Z5240,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2121 121),Z5728,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z7220,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z751 71),Z4500,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z5448,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2344 u125 125),Z5839,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3708,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,Z4716,Z1074,Z1074⟩,⟨(R Z1865 u108 108),Z5557,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2629,(R Z6804 u52 52),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z340 7),(R Z3903 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R Z5150 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2010 71),Z5658,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6972 u28 28),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4362,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1490,Z5270,Z1490,Z1490⟩,⟨(R Z2187 u122 122),Z5758,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z3060 121),(R Z7276 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4554,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1730,Z5469,Z1730,Z1730⟩,⟨(R Z2424 u63 63),Z5985,(R Z2424 u63 63),(R Z2424 u63 63)⟩,⟨Z3471,Z7581,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R Z7690 u28 28),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),Z4600,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R u44 Z2461 44),(R Z6443 u52 52),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5095 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1908,Z5588,Z1908,Z1908⟩,⟨Z2663,Z6860,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z415 65),(R Z4176 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1352,(R Z5178 u84 84),Z1352,Z1352⟩,⟨Z2059,Z5681,Z2059,Z2059⟩,⟨Z2917,Z7059,Z2917,Z2917⟩⟩,⟨⟨(R u14 Z653 14),Z4430,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u127 Z1586 127),Z5307,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨Z3321,(R Z7351 u52 52),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z4638,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1805,Z5518,Z1805,Z1805⟩,⟨(R u57 Z2518 57),(R Z6729 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z308 7),Z3826,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5116 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨Z2738,(R Z6891 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u90 Z476 90),Z4226,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1386,Z5219,Z1386,Z1386⟩,⟨Z2079,Z5700,Z2079,Z2079⟩,⟨(R u57 Z2946 57),Z7155,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4474,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5434,Z1638,Z1638⟩,⟨(R Z2316 u46 46),Z5820,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z7421 u52 52),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3661,(R Z7821 u52 52),(R u65 Z63 65)⟩,⟨Z1046,Z4676,Z1046,Z1046⟩,⟨(R u44 Z1833 44),Z5542,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6779,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5133 u84 84),Z1222,Z1222⟩,⟨Z1973,Z5639,Z1973,Z1973⟩,⟨(R u126 Z2809 126),Z6927,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z545,Z4338,Z545,Z545⟩,⟨(R u76 Z1439 76),Z5248,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z7241,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u14 Z774 14),Z4508,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1698 65),Z5452,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2377 126),Z5845,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R Z7510 u52 52),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3725,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5059 u84 84),Z1079,Z1079⟩,⟨(R Z1869 u108 108),Z5562,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2637 u52 52),Z6811,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5155 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u71 Z2018 71),Z5663,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R Z6982 u28 28),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4376,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5275,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2194 44),Z5765,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7296,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),Z4562,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1741,Z5474,Z1741,Z1741⟩,⟨Z2428,Z6031,Z2428,Z2428⟩,⟨Z3501,(R Z7592 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,Z7705,(R u1 Z16 1)⟩,⟨Z917,Z4610,Z917,Z917⟩,⟨Z1765,Z5497,Z1765,Z1765⟩,⟨Z2482,Z6497,Z2482,Z2482⟩⟩,⟨⟨(R u14 Z261 14),Z3784,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u7 Z1132 7),(R Z5099 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1921,Z5592,Z1921,Z1921⟩,⟨Z2698,Z6866,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z424 65),(R Z4184 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5187 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2067,Z5685,Z2067,Z2067⟩,⟨(R u57 Z2933 57),Z7071,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4442,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u127 Z1594 127),Z5419,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u44 Z2247 44),Z5799,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3328,(R Z7357 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R (R Z7752 u28 28) u52 52),(R u65 Z33 65)⟩,⟨Z971,Z4644,Z971,Z971⟩,⟨Z1815,Z5523,Z1815,Z1815⟩,⟨(R u121 Z2541 121),Z6745,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨Z1956,Z5621,Z1956,Z1956⟩,⟨(R Z2744 u54 54),Z6895,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u90 Z486 90),Z4246,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1391,Z5225,Z1391,Z1391⟩,⟨Z2083,Z5709,Z2083,Z2083⟩,⟨(R u121 Z2957 121),Z7174,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z736 71),Z4484,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5438,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2321,Z5826,Z2321,Z2321⟩,⟨Z3385,(R Z7447 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R Z7835 u52 52),(R u65 Z67 65)⟩,⟨Z1056,Z4695,Z1056,Z1056⟩,⟨Z1848,Z5547,Z1848,Z1848⟩,⟨Z2599,Z6785,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z332 71),Z3873,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5138 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z1977,Z5647,Z1977,Z1977⟩,⟨(R u126 Z2816 126),(R Z6936 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4346,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1464,Z5252,Z1464,Z1464⟩,⟨(R u44 Z2140 44),Z5744,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u121 Z3046 121),(R Z7252 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z801 76),Z4526,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z5458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),Z5853,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,(R Z7523 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3737,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5064 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1874,Z5567,Z1874,Z1874⟩,⟨(R u119 Z2644 119),(R Z6829 u28 28),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4136 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1279 121),(R Z5162 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5667,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z2878,(R Z6996 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z605 14),Z4386,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1558,Z5285,Z1558,Z1558⟩,⟨Z2206,Z5771,Z2206,Z2206⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7301,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1749,Z5478,Z1749,Z1749⟩,⟨Z2434,(R Z6095 u52 52),Z2434,Z2434⟩,⟨Z3512,(R Z7610 u52 52),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R Z7716 u52 52),(R u65 Z20 65)⟩,⟨Z935,Z4624,Z935,Z935⟩,⟨Z1789,Z5503,Z1789,Z1789⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6525 u52 52),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨Z289,Z3792,Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5105 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1925,Z5596,Z1925,Z1925⟩,⟨Z2706,(R Z6881 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z431 65),Z4204,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,Z5210,Z1372,Z1372⟩,⟨Z2071,Z5690,Z2071,Z2071⟩,⟨(R u57 Z2938 57),Z7100,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z705,Z4452,Z705,Z705⟩,⟨Z1600,Z5424,Z1600,Z1600⟩,⟨(R u44 Z2254 44),Z5805,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3341,Z7383,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7769,(R u1 Z37 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4656,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1819,Z5527,Z1819,Z1819⟩,⟨(R u121 Z2548 121),Z6753,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3837,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1199,(R Z5124 u84 84),Z1199,Z1199⟩,⟨Z1962,Z5626,Z1962,Z1962⟩,⟨(R u119 Z2758 119),Z6901,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R Z518 u12 12),Z4320,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5233,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u121 Z2112 121),Z5721,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7199,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4490,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5444,Z1659,Z1659⟩,⟨Z2334,Z5832,Z2334,Z2334⟩,⟨Z3413,Z7461,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3690,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,Z4702,Z1067,Z1067⟩,⟨Z1856,Z5552,Z1856,Z1856⟩,⟨(R Z2610 u122 122),Z6794,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3877,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5144 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u7 Z1990 7),Z5654,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6959,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R u76 Z584 76),Z4354,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1472 u30 30),Z5258,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2180,Z5753,Z2180,Z2180⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7265,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z808 u78 78),Z4542,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1723,Z5464,Z1723,Z1723⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,⟨Z3456,(R Z7559 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3754,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,(R Z5069 u84 84),Z1105,Z1105⟩,⟨Z1893,Z5573,Z1893,Z1893⟩,⟨Z2649,(R Z6837 u52 52),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z368 71),(R Z4152 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1322 90),(R Z5167 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2042,Z5672,Z2042,Z2042⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z7014 u52 52),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z638,Z4403,Z638,Z638⟩,⟨(R Z1577 u63 63),Z5289,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2232,Z5779,Z2232,Z2232⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7320,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z877,Z4578,Z877,Z877⟩,⟨Z1753,Z5483,Z1753,Z1753⟩,⟨Z2440,Z6245,Z2440,Z2440⟩,⟨Z3521,(R Z7625 u52 52),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,(R Z7647 u28 28),(R u1 Z5 1)⟩,⟨Z897,Z4592,Z897,Z897⟩,⟨Z1758,Z5489,Z1758,Z1758⟩,⟨Z2449,(R Z6341 u52 52),Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5092 u84 84),Z1121,Z1121⟩,⟨Z1902,Z5582,Z1902,Z1902⟩,⟨(R u119 Z2657 119),Z6856,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4164 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5174 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2056,Z5677,Z2056,Z2056⟩,⟨(R u119 Z2911 119),Z7055,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R Z649 u78 78),Z4422,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1582,Z5301,Z1582,Z1582⟩,⟨(R Z2238 u108 108),Z5789,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7333 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R Z7736 u28 28),(R u65 Z26 65)⟩,⟨Z958,Z4632,Z958,Z958⟩,⟨Z1796,Z5513,Z1796,Z1796⟩,⟨Z2507,Z6723,Z2507,Z2507⟩⟩,⟨⟨(R Z298 u78 78),Z3808,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5112 u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5610,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2717 u84 84),Z6888,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4218,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨Z2076,Z5696,Z2076,Z2076⟩,⟨(R u57 Z2943 57),(R Z7132 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4469,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5431,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2295,Z5814,Z2295,Z2295⟩,⟨Z3357,(R Z7409 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R Z7806 u52 52),(R u1 Z44 1)⟩,⟨Z1038,Z4666,Z1038,Z1038⟩,⟨(R u44 Z1827 44),Z5538,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6769 u28 28),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5130 u84 84),Z1210,Z1210⟩,⟨Z1969,Z5633,Z1969,Z1969⟩,⟨(R u126 Z2803 126),(R Z6922 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4332,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5243,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2123 121),Z5729,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3020 57),(R Z7228 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z758,Z4502,Z758,Z758⟩,⟨(R u65 Z1692 65),Z5449,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2345 u125 125),Z5841,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3428,Z7494,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3710,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z4722,Z1075,Z1075⟩,⟨(R Z1866 u108 108),Z5559,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2633,Z6807,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z341 7),Z3914,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5151 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u71 Z2012 71),Z5659,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6974,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4364,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5272,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2188 u108 108) u122 122),Z5759,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3071,(R Z7281 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z840 65),Z4556,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,Z5470,Z1734,Z1734⟩,⟨(R Z2425 u63 63),Z5987,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3472,Z7582,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R Z7692 u28 28),(R u1 Z13 1)⟩,⟨Z909,Z4602,Z909,Z909⟩,⟨Z1762,Z5494,Z1762,Z1762⟩,⟨Z2463,(R Z6455 u28 28),Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5096 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1914,Z5589,Z1914,Z1914⟩,⟨Z2693,(R Z6861 u52 52),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),(R Z4178 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5179 u84 84),Z1358,Z1358⟩,⟨Z2061,Z5682,Z2061,Z2061⟩,⟨Z2920,Z7060,Z2920,Z2920⟩⟩,⟨⟨(R u14 Z654 14),Z4432,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u127 Z1588 127),Z5308,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u44 Z2243 44),Z5794,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3323,(R Z7353 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R Z7743 u28 28),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),Z4639,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1808,Z5519,Z1808,Z1808⟩,⟨(R u57 Z2521 57),Z6740,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3827,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z5117 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1952,Z5617,Z1952,Z1952⟩,⟨(R (R Z2740 u54 54) u55 55),Z6892,(R (R Z2740 u54 54) u55 55),(R (R Z2740 u54 54) u55 55)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4228,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1388,Z5220,Z1388,Z1388⟩,⟨Z2080,Z5702,Z2080,Z2080⟩,⟨(R u57 Z2948 57),(R Z7156 u52 52),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4476,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,Z5435,Z1640,Z1640⟩,⟨(R Z2318 u46 46),Z5821,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,(R Z7442 u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3663,Z7824,(R u65 Z64 65)⟩,⟨Z1049,Z4684,Z1049,Z1049⟩,⟨(R u44 Z1836 44),Z5543,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2590,Z6780,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z329 71),Z3864,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5134 u84 84),Z1223,Z1223⟩,⟨Z1974,Z5641,Z1974,Z1974⟩,⟨(R u126 Z2812 126),Z6933,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4340,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1447,Z5249,Z1447,Z1447⟩,⟨Z2131,Z5739,Z2131,Z2131⟩,⟨(R u57 Z3033 57),(R Z7246 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z783 u12 12),Z4514,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1700 65),Z5454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2380 126),Z5847,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,(R Z7512 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3732,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨(R Z1870 u108 108),Z5563,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2638 u52 52) u55 55),Z6813,(R (R Z2638 u52 52) u55 55),(R (R Z2638 u52 52) u55 55)⟩⟩,⟨⟨(R u71 Z361 71),Z3955,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1274 121),(R Z5157 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5664,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6986,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z599,Z4380,Z599,Z599⟩,⟨(R Z1499 u125 125),Z5278,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2196 44),Z5766,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7297 u28 28),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1743,Z5475,Z1743,Z1743⟩,⟨Z2429,Z6041,Z2429,Z2429⟩,⟨Z3503,(R (R Z7595 u28 28) u52 52),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R Z7710 u52 52),(R u1 Z17 1)⟩,⟨Z922,Z4612,Z922,Z922⟩,⟨Z1773,Z5499,Z1773,Z1773⟩,⟨Z2484,Z6507,Z2484,Z2484⟩⟩,⟨⟨(R u14 Z267 14),Z3786,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1135 7),(R Z5100 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1922,Z5593,Z1922,Z1922⟩,⟨Z2700,(R Z6867 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z427 65),Z4194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5188 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2068,Z5687,Z2068,Z2068⟩,⟨(R u57 Z2935 57),(R Z7072 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4444,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u127 Z1595 127),Z5421,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u44 Z2248 44),Z5800,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3333,(R (R Z7360 u28 28) u52 52),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7754 u28 28),(R u65 Z34 65)⟩,⟨Z973,Z4650,Z973,Z973⟩,⟨Z1816,Z5524,Z1816,Z1816⟩,⟨(R u121 Z2542 121),(R Z6746 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3832,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨Z1957,Z5622,Z1957,Z1957⟩,⟨(R u119 Z2748 119),Z6896,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z493,Z4248,Z493,Z493⟩,⟨Z1392,Z5227,Z1392,Z1392⟩,⟨(R u57 Z2086 57),Z5713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7178 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4486,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5439,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2323,Z5828,Z2323,Z2323⟩,⟨Z3386,(R Z7448 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1058,Z4696,Z1058,Z1058⟩,⟨Z1850,Z5548,Z1850,Z1850⟩,⟨Z2602,Z6786,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z333 71),Z3874,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5140 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u7 Z1981 7),Z5648,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),Z6937,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4348,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1469 u30 30),Z5253,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 Z2151 44),Z5745,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u121 Z3047 121),(R Z7254 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u76 Z802 76),Z4532,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1706,Z5460,Z1706,Z1706⟩,⟨(R u126 Z2391 126),Z5855,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R (R Z7529 u28 28) u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3738,Z164,Z164⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5065 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1876,Z5568,Z1876,Z1876⟩,⟨(R u119 Z2645 119),Z6831,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4142 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R Z5163 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2030,Z5668,Z2030,Z2030⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u14 Z609 14),Z4392,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1564,Z5286,Z1564,Z1564⟩,⟨Z2207,Z5772,Z2207,Z2207⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7307,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z856 65),Z4571,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨(R u127 Z2435 127),(R Z6163 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3515,Z7612,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7721 u52 52),(R u65 Z21 65)⟩,⟨Z938,Z4626,Z938,Z938⟩,⟨Z1790,Z5504,Z1790,Z1790⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6527 u52 52),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R Z294 u78 78),Z3801,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),(R Z5106 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1928,Z5604,Z1928,Z1928⟩,⟨Z2713,Z6884,Z2713,Z2713⟩⟩,⟨⟨Z436,Z4206,Z436,Z436⟩,⟨Z1373,Z5211,Z1373,Z1373⟩,⟨Z2072,Z5691,Z2072,Z2072⟩,⟨(R u57 Z2939 57),(R Z7105 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4456,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u44 Z2256 44),Z5808,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3351,(R Z7386 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7780 u52 52),(R u1 Z38 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4658,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u44 Z1820 44),Z5528,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z2550 121),Z6756,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3839,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1200,(R Z5125 u84 84),Z1200,Z1200⟩,⟨Z1963,Z5627,Z1963,Z1963⟩,⟨(R u119 Z2761 119),Z6910,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z519,Z4322,Z519,Z519⟩,⟨(R u90 Z1424 90),Z5235,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2115 121),Z5722,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7204,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z746 71),Z4492,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5445,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2336,Z5833,Z2336,Z2336⟩,⟨Z3420,(R Z7466 u52 52),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z88,Z88⟩,⟨Z1070,Z4703,Z1070,Z1070⟩,⟨Z1857,Z5553,Z1857,Z1857⟩,⟨(R Z2611 u122 122),(R Z6796 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3878,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5145 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1992 7),Z5655,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6960,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R u76 Z586 76),Z4356,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1484,Z5266,Z1484,Z1484⟩,⟨(R (R Z2183 u108 108) u122 122),Z5754,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7270 u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z811,Z4544,Z811,Z811⟩,⟨Z1724,Z5466,Z1724,Z1724⟩,⟨Z2412,Z5864,Z2412,Z2412⟩,⟨Z3458,(R Z7564 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3756,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z5071 u84 84),Z1108,Z1108⟩,⟨Z1894,Z5575,Z1894,Z1894⟩,⟨(R u119 Z2651 119),(R Z6840 u28 28),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4154 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 Z1328 90),(R Z5168 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2044,Z5673,Z2044,Z2044⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7017,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z641,Z4408,Z641,Z641⟩,⟨(R Z1578 u63 63),Z5290,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2233,Z5781,Z2233,Z2233⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7321,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R Z885 u26 26),Z4580,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1754,Z5484,Z1754,Z1754⟩,⟨(R u127 Z2441 127),(R Z6255 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3522,(R Z7630 u52 52),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R (R Z7650 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R u90 Z899 90),Z4594,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1759,Z5490,Z1759,Z1759⟩,⟨Z2454,Z6405,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5093 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1903,Z5584,Z1903,Z1903⟩,⟨(R u119 Z2658 119),Z6857,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4168 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5175 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2057,Z5678,Z2057,Z2057⟩,⟨(R u119 Z2914 119),Z7056,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R Z650 u78 78),Z4424,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1583 127),Z5304,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2239 u108 108),Z5791,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3318,(R Z7341 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R (R Z7739 u28 28) u52 52),(R u65 Z27 65)⟩,⟨Z961,Z4636,Z961,Z961⟩,⟨Z1799,Z5514,Z1799,Z1799⟩,⟨(R u57 Z2509 57),Z6724,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3809,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5113 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5613,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2718 u84 84),Z6889,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4220,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨Z2077,Z5698,Z2077,Z2077⟩,⟨(R u57 Z2944 57),(R Z7150 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4471,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5432,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2310,Z5818,Z2310,Z2310⟩,⟨Z3359,Z7412,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R Z7810 u52 52),(R u1 Z45 1)⟩,⟨Z1041,Z4668,Z1041,Z1041⟩,⟨(R u44 Z1829 44),Z5539,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6772,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5131 u84 84),Z1212,Z1212⟩,⟨Z1971,Z5634,Z1971,Z1971⟩,⟨(R u126 Z2806 126),Z6923,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z526 76),Z4334,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 Z1433 90),Z5244,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2125 121),Z5730,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3021 57),(R Z7236 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z761 14),Z4504,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1694 65),Z5450,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2346 u125 125),Z5843,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3430,(R Z7499 u52 52),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3712,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,Z4724,Z1076,Z1076⟩,⟨Z1867,Z5560,Z1867,Z1867⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6808 u28 28),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z342 7),Z3918,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5153 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5660,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6976,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4372,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5273,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2189,Z5763,Z2189,Z2189⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7294,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4558,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1739,Z5471,Z1739,Z1739⟩,⟨(R Z2426 u63 63),(R Z6023 u52 52),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3489,(R Z7586 u52 52),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R (R Z7695 u28 28) u52 52),(R u1 Z14 1)⟩,⟨(R u90 Z910 90),Z4603,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1763,Z5495,Z1763,Z1763⟩,⟨(R u44 Z2472 44),(R Z6493 u28 28),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5097 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1919,Z5590,Z1919,Z1919⟩,⟨Z2695,Z6863,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z421 65),(R Z4180 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1359,(R Z5181 u84 84),Z1359,Z1359⟩,⟨Z2062,Z5683,Z2062,Z2062⟩,⟨Z2923,Z7069,Z2923,Z2923⟩⟩,⟨⟨(R u14 Z657 14),Z4434,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u127 Z1589 127),Z5310,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u44 Z2244 44),Z5796,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3326,(R Z7355 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R (R Z7746 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R Z968 u84 84),Z4640,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1813,Z5521,Z1813,Z1813⟩,⟨(R u121 Z2535 121),Z6741,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3828,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5118 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1953,Z5618,Z1953,Z1953⟩,⟨(R (R Z2741 u54 54) u55 55),Z6893,(R (R Z2741 u54 54) u55 55),(R (R Z2741 u54 54) u55 55)⟩⟩,⟨⟨(R u76 Z481 76),Z4235,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,Z5222,Z1389,Z1389⟩,⟨Z2081,Z5703,Z2081,Z2081⟩,⟨(R u121 Z2955 121),Z7158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4478,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1649,Z5436,Z1649,Z1649⟩,⟨(R Z2319 u46 46),Z5823,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3382,(R Z7444 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R Z7825 u52 52),(R u65 Z65 65)⟩,⟨Z1051,Z4686,Z1051,Z1051⟩,⟨Z1845,Z5544,Z1845,Z1845⟩,⟨Z2596,Z6782,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z330 71),Z3866,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5135 u84 84),Z1224,Z1224⟩,⟨Z1975,Z5644,Z1975,Z1975⟩,⟨(R u126 Z2813 126),Z6934,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4342,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1458,Z5250,Z1458,Z1458⟩,⟨Z2136,Z5741,Z2136,Z2136⟩,⟨(R u57 Z3034 57),(R Z7248 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z790 76),Z4516,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1701 65),Z5455,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2382 126),Z5848,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7515,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨Z1088,(R Z5061 u84 84),Z1088,Z1088⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u119 Z2640 119),(R Z6816 u52 52),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4122 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5158 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2021 71),Z5665,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u119 Z2869 119) 127),(R Z6990 u52 52),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u14 Z602 14),Z4382,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1553,Z5282,Z1553,Z1553⟩,⟨(R u44 Z2198 44),Z5768,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7298,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z851 65),Z4566,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5476,Z1744,Z1744⟩,⟨(R u127 Z2430 127),Z6043,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3505,Z7605,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7713,(R u1 Z18 1)⟩,⟨Z924,Z4614,Z924,Z924⟩,⟨Z1787,Z5500,Z1787,Z1787⟩,⟨Z2489,Z6513,Z2489,Z2489⟩⟩,⟨⟨Z270,Z3787,Z270,Z270⟩,⟨(R u7 Z1137 7),(R Z5102 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1923,Z5594,Z1923,Z1923⟩,⟨Z2703,Z6875,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z428 65),Z4196,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,(R Z5190 u84 84),Z1369,Z1369⟩,⟨Z2069,Z5688,Z2069,Z2069⟩,⟨(R u57 Z2936 57),Z7073,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4446,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u127 Z1597 127),Z5422,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u44 Z2250 44),Z5802,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3335,(R Z7375 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z35,Z3617,(R (R Z7761 u28 28) u52 52),Z35⟩,⟨Z976,Z4654,Z976,Z976⟩,⟨Z1817,Z5525,Z1817,Z1817⟩,⟨(R u121 Z2544 121),Z6749,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3833,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1195,(R Z5122 u84 84),Z1195,Z1195⟩,⟨Z1960,Z5623,Z1960,Z1960⟩,⟨(R u119 Z2749 119),Z6898,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨(R Z514 u12 12),Z4314,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z5231,Z1393,Z1393⟩,⟨(R u57 Z2089 57),Z5714,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2962 121),(R Z7186 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4487,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5441,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2325,Z5829,Z2325,Z2325⟩,⟨Z3388,(R Z7450 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1060,Z4699,Z1060,Z1060⟩,⟨Z1851,Z5549,Z1851,Z1851⟩,⟨(R Z2607 u122 122),Z6788,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨(R Z1231 u84 84),(R Z5141 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u7 Z1984 7),Z5650,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2821,Z6938,Z2821,Z2821⟩⟩,⟨⟨(R u76 Z580 76),Z4350,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1470 u30 30),Z5254,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2161 u46 46),Z5748,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3048 121),(R (R Z7255 u28 28) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z803 76),Z4535,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1712,Z5461,Z1712,Z1712⟩,⟨(R Z2396 u78 78),Z5857,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3454,Z7532,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5066 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1877,Z5569,Z1877,Z1877⟩,⟨(R u119 Z2646 119),Z6832,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4144 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1316 90),(R Z5165 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2038,Z5669,Z2038,Z2038⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z7009,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z625,Z4396,Z625,Z625⟩,⟨Z1565,Z5287,Z1565,Z1565⟩,⟨Z2226,Z5775,Z2226,Z2226⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7311,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z859,Z4574,Z859,Z859⟩,⟨Z1751,Z5481,Z1751,Z1751⟩,⟨(R u127 Z2437 127),Z6191,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3517,Z7613,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7725 u52 52),(R u65 Z22 65)⟩,⟨Z940,Z4628,Z940,Z940⟩,⟨Z1792,Z5506,Z1792,Z1792⟩,⟨(R Z2504 u128 128),(R (R Z6563 u28 28) u52 52),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z295 u78 78),Z3803,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5107 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨(R Z2714 u84 84),Z6885,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z440,Z4208,Z440,Z440⟩,⟨Z1375,Z5212,Z1375,Z1375⟩,⟨Z2073,Z5693,Z2073,Z2073⟩,⟨(R u57 Z2940 57),Z7121,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4460,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5427,Z1614,Z1614⟩,⟨(R u44 Z2259 44),Z5809,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3352,(R Z7390 u52 52),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7798,(R u1 Z39 1)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨Z1822,Z5529,Z1822,Z1822⟩,⟨(R u121 Z2551 121),Z6757,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3841,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5127 u84 84),Z1203,Z1203⟩,⟨Z1965,Z5628,Z1965,Z1965⟩,⟨Z2764,(R Z6915 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z520 76),Z4324,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1426 76),Z5237,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2117 121),Z5723,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7208,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z748 71),Z4494,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5446,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨Z3422,(R Z7472 u52 52),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3692,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z4704,Z1072,Z1072⟩,⟨Z1860,Z5554,Z1860,Z1860⟩,⟨(R Z2612 u122 122),Z6798,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3879,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z5656,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2857 119),Z6965,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R u76 Z589 76),Z4358,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1485,Z5268,Z1485,Z1485⟩,⟨(R (R Z2185 u108 108) u122 122),Z5755,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u121 Z3058 121),Z7272,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4546,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1726,Z5467,Z1726,Z1726⟩,⟨(R Z2422 u63 63),Z5866,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3469,(R Z7576 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z194,Z3757,Z194,Z194⟩,⟨Z1109,(R Z5089 u84 84),Z1109,Z1109⟩,⟨Z1897,Z5578,Z1897,Z1897⟩,⟨(R u119 Z2652 119),(R Z6841 u28 28),(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4156 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5170 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨(R u119 Z2905 119),(R Z7020 u52 52),(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z644,Z4412,Z644,Z644⟩,⟨(R Z1579 u63 63),Z5294,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2235,Z5783,Z2235,Z2235⟩,⟨(R u127 (R u119 Z3255 119) 127),(R Z7322 u28 28),(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z887,Z4582,Z887,Z887⟩,⟨Z1755,Z5485,Z1755,Z1755⟩,⟨(R u127 Z2443 127),Z6269,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3524,Z7635,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R Z7688 u28 28),(R u1 Z7 1)⟩,⟨(R u90 Z907 90),Z4596,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1760,Z5491,Z1760,Z1760⟩,⟨(R u44 Z2459 44),Z6407,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5094 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1905,Z5587,Z1905,Z1905⟩,⟨Z2659,Z6858,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z398 1),(R Z4171 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R Z5176 u84 84),Z1341,Z1341⟩,⟨Z2058,Z5680,Z2058,Z2058⟩,⟨Z2916,(R Z7058 u28 28),Z2916,Z2916⟩⟩,⟨⟨Z651,Z4428,Z651,Z651⟩,⟨Z1584,Z5305,Z1584,Z1584⟩,⟨(R Z2240 u108 108),Z5792,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,(R Z7343 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4637,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1802,Z5517,Z1802,Z1802⟩,⟨(R u57 Z2512 57),Z6726,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5115 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5614,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2719,Z6890,Z2719,Z2719⟩⟩,⟨⟨(R u76 Z470 76),Z4224,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1384,Z5218,Z1384,Z1384⟩,⟨Z2078,Z5699,Z2078,Z2078⟩,⟨(R u57 Z2945 57),Z7153,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4472,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5433,Z1637,Z1637⟩,⟨Z2313,Z5819,Z2313,Z2313⟩,⟨Z3372,Z7416,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7815 u52 52),(R u65 Z62 65)⟩,⟨Z1044,Z4675,Z1044,Z1044⟩,⟨Z1831,Z5540,Z1831,Z1831⟩,⟨(R Z2585 u54 54),Z6774,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5132 u84 84),Z1217,Z1217⟩,⟨Z1972,Z5636,Z1972,Z1972⟩,⟨(R u126 Z2807 126),Z6924,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z529 76),Z4336,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5245,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u121 Z2126 121),Z5734,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3022 57),(R Z7238 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z772 14),Z4506,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u65 Z1695 65),Z5451,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2347 u125 125),Z5844,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7505,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5058 u84 84),Z1077,Z1077⟩,⟨(R Z1868 u108 108),Z5561,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2635 u52 52) u55 55),Z6810,(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z343 7),Z3934,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5154 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u71 Z2016 71),Z5661,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u119 Z2865 119) 127),(R Z6980 u52 52),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4374,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5274,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 Z2193 44),Z5764,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7295,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4560,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1740,Z5473,Z1740,Z1740⟩,⟨(R Z2427 u63 63),Z6029,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3498,(R Z7590 u28 28),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7703 u52 52),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),Z4608,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1764,Z5496,Z1764,Z1764⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6495 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3783,Z247,Z247⟩,⟨Z1129,(R Z5098 u84 84),Z1129,Z1129⟩,⟨Z1920,Z5591,Z1920,Z1920⟩,⟨Z2697,Z6864,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z422 65),(R Z4182 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5185 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2064,Z5684,Z2064,Z2064⟩,⟨(R Z2930 u128 128),Z7070,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4440,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u127 Z1592 127),Z5418,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u44 Z2245 44),Z5798,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3327,(R Z7356 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R Z7749 u28 28),(R u65 Z32 65)⟩,⟨Z969,Z4642,Z969,Z969⟩,⟨Z1814,Z5522,Z1814,Z1814⟩,⟨(R u121 Z2538 121),Z6743,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3829,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5119 u84 84),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1955,Z5619,Z1955,Z1955⟩,⟨(R (R Z2743 u54 54) u55 55),Z6894,(R (R Z2743 u54 54) u55 55),(R (R Z2743 u54 54) u55 55)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4244,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1390,Z5223,Z1390,Z1390⟩,⟨Z2082,Z5705,Z2082,Z2082⟩,⟨(R u121 Z2956 121),Z7173,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z733 71),Z4482,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1653 u94 94),Z5437,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2320 u46 46),Z5824,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3384,(R Z7446 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R Z7830 u52 52),(R u65 Z66 65)⟩,⟨Z1054,Z4688,Z1054,Z1054⟩,⟨Z1847,Z5546,Z1847,Z1847⟩,⟨Z2598,(R Z6783 u28 28),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z331 71),Z3868,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R Z5136 u84 84),Z1228,Z1228⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨(R u126 Z2815 126),Z6935,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4344,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,Z5251,Z1461,Z1461⟩,⟨(R u44 Z2138 44),Z5743,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7250 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u76 Z791 76),Z4524,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1703 65),Z5457,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),Z5850,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3449,(R Z7520 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5063 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1873,Z5566,Z1873,Z1873⟩,⟨Z2642,Z6822,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z363 71),(R Z4131 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5159 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5666,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u119 Z2874 119),(R Z6992 u28 28),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u14 Z603 14),Z4384,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1554,Z5283,Z1554,Z1554⟩,⟨Z2200,Z5770,Z2200,Z2200⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7299,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z853 65),Z4568,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,Z5477,Z1746,Z1746⟩,⟨(R u127 Z2433 127),Z6059,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3509,Z7606,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7715,(R u65 Z19 65)⟩,⟨Z926,Z4616,Z926,Z926⟩,⟨Z1788,Z5501,Z1788,Z1788⟩,⟨Z2495,Z6521,Z2495,Z2495⟩⟩,⟨⟨Z285,Z3789,Z285,Z285⟩,⟨(R u7 Z1141 7),(R Z5103 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z5595,Z1924,Z1924⟩,⟨Z2704,(R Z6876 u52 52),Z2704,Z2704⟩⟩,⟨⟨(R u65 Z430 65),Z4200,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,Z5208,Z1370,Z1370⟩,⟨Z2070,Z5689,Z2070,Z2070⟩,⟨(R u57 Z2937 57),Z7074,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4451,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨(R u127 Z1598 127),Z5423,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u44 Z2253 44),Z5803,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3339,(R Z7381 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7766 u28 28) u52 52),(R u1 Z36 1)⟩,⟨Z982,Z4655,Z982,Z982⟩,⟨Z1818,Z5526,Z1818,Z1818⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3835,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1197,(R Z5123 u84 84),Z1197,Z1197⟩,⟨Z1961,Z5625,Z1961,Z1961⟩,⟨(R u119 Z2757 119),(R Z6899 u52 52),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R Z515 u12 12),Z4316,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 Z1421 90),Z5232,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u57 Z2095 57),Z5715,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4488,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5443,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2330,Z5830,Z2330,Z2330⟩,⟨Z3390,(R (R Z7451 u28 28) u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1064,Z4700,Z1064,Z1064⟩,⟨Z1854,Z5551,Z1854,Z1854⟩,⟨(R Z2608 u122 122),(R Z6791 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3876,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z5142 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u7 Z1986 7),Z5653,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2852 119),(R Z6957 u52 52),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R u76 Z583 76),Z4352,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1471 u30 30),Z5256,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2171,Z5750,Z2171,Z2171⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7258,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z804,Z4540,Z804,Z804⟩,⟨Z1720,Z5462,Z1720,Z1720⟩,⟨Z2401,Z5858,Z2401,Z2401⟩,⟨Z3455,Z7547,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3750,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1103,(R Z5067 u84 84),Z1103,Z1103⟩,⟨Z1879,Z5570,Z1879,Z1879⟩,⟨Z2647,Z6834,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1317 90),(R Z5166 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2041,Z5670,Z2041,Z2041⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7010,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z637,Z4400,Z637,Z637⟩,⟨Z1574,Z5288,Z1574,Z1574⟩,⟨Z2230,Z5777,Z2230,Z2230⟩,⟨(R u126 Z3207 126),Z7313,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z864,Z4576,Z864,Z864⟩,⟨Z1752,Z5482,Z1752,Z1752⟩,⟨(R u127 Z2439 127),(R Z6195 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3519,(R Z7616 u52 52),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7730 u52 52),(R u65 Z23 65)⟩,⟨Z942,Z4630,Z942,Z942⟩,⟨Z1793,Z5509,Z1793,Z1793⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6623 u52 52),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z296,Z3805,Z296,Z296⟩,⟨(R u71 Z1161 71),(R Z5108 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1937,Z5608,Z1937,Z1937⟩,⟨(R Z2715 u84 84),Z6886,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u14 Z447 14),Z4214,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨Z2074,Z5694,Z2074,Z2074⟩,⟨(R u57 Z2941 57),(R Z7126 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4462,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5428,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5811,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3353,Z7398,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7800,(R u1 Z40 1)⟩,⟨Z1028,Z4662,Z1028,Z1028⟩,⟨(R u44 Z1823 44),Z5530,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2556,Z6759,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1205,(R Z5128 u84 84),Z1205,Z1205⟩,⟨Z1966,Z5630,Z1966,Z1966⟩,⟨(R Z2770 u125 125),Z6919,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z522 76),Z4328,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1427,Z5239,Z1427,Z1427⟩,⟨(R u121 Z2119 121),Z5725,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7216,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z749 71),Z4498,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5447,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u125 125),Z5838,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3425,Z7490,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,Z4712,Z1073,Z1073⟩,⟨Z1863,Z5556,Z1863,Z1863⟩,⟨Z2613,Z6799,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z339 7),Z3881,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R Z5148 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2007 71),Z5657,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2858 119),(R Z6969 u52 52),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 Z593 76),Z4360,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,Z5269,Z1487,Z1487⟩,⟨(R (R Z2186 u108 108) u122 122),Z5757,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z3059 121),Z7273,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4548,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z5468,Z1729,Z1729⟩,⟨Z2423,Z5869,Z2423,Z2423⟩,⟨Z3470,(R Z7578 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z5090 u84 84),Z1114,Z1114⟩,⟨Z1898,Z5579,Z1898,Z1898⟩,⟨Z2655,(R Z6843 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z386,(R Z4160 u84 84),Z386,Z386⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5172 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2052,Z5675,Z2052,Z2052⟩,⟨(R u119 Z2907 119),Z7037,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R Z646 u78 78),Z4414,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1580,Z5296,Z1580,Z1580⟩,⟨(R Z2236 u108 108),Z5784,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3256 127),(R Z7330 u52 52),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4584,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1756,Z5486,Z1756,Z1756⟩,⟨(R u127 Z2444 127),Z6271,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3527,(R Z7641 u52 52),Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37521 ok37521)
